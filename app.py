"""
Inbox Placement Tester
----------------------
Send test mails through SMTP2GO from YOUR domains to seed mailboxes YOU own
(Gmail / Yahoo / AOL / other IMAP), then read the seed inboxes over IMAP and
record which folder each test landed in.

Run:  pip install -r requirements.txt
      streamlit run app.py

IMPORTANT: seed accounts are only READ (IMAP). Never send through the seed
provider's own SMTP, or every mail will land in the inbox and prove nothing.
"""
import imaplib
import itertools
import random
import re
import shutil
import smtplib
import sqlite3
import subprocess
import time
import uuid
from datetime import datetime, timezone
from email import message_from_bytes
from email.message import EmailMessage
from email.utils import formataddr, formatdate, make_msgid

import dns.resolver
import pandas as pd
import streamlit as st

DB_PATH = "placement.db"
IMAP_HOSTS = {
    "Gmail": "imap.gmail.com",
    "Yahoo": "imap.mail.yahoo.com",
    "AOL": "imap.aol.com",
    "Custom": "",
}
RESERVED = {"from", "to", "subject", "date", "message-id", "mime-version",
            "content-type", "content-transfer-encoding", "x-placement-test-id"}
FOLDER_SKIP = re.compile(r"\b(all mail|sent|sent mail|drafts?|trash|deleted|bin)\b", re.I)
SPAM_RE = re.compile(r"spam|junk|bulk", re.I)
LIST_RE = re.compile(r'\((?P<flags>.*?)\) (?:"(?P<delim>.*)"|NIL) (?P<name>.*)')


# --------------------------------------------------------------------------
# Database
# --------------------------------------------------------------------------
def db():
    con = sqlite3.connect(DB_PATH)
    con.row_factory = sqlite3.Row
    con.execute(
        """CREATE TABLE IF NOT EXISTS tests(
        test_id TEXT PRIMARY KEY, run_id TEXT, domain TEXT, from_name TEXT,
        subject TEXT, content_id TEXT, seed TEXT, provider TEXT, sent_at TEXT,
        send_error TEXT, folder TEXT, placement TEXT, spf TEXT, dkim TEXT,
        dmarc TEXT, checked_at TEXT)"""
    )
    con.execute(
        """CREATE TABLE IF NOT EXISTS contents(
        run_id TEXT, label TEXT, body TEXT, PRIMARY KEY(run_id, label))"""
    )
    return con


def now():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


# --------------------------------------------------------------------------
# Input parsing + message building
# --------------------------------------------------------------------------
def parse_lines(text):
    return [l.strip() for l in (text or "").splitlines() if l.strip()]


def parse_headers(text):
    out = []
    for line in parse_lines(text):
        if ":" in line:
            k, v = line.split(":", 1)
            if k.strip().lower() not in RESERVED:
                out.append((k.strip(), v.strip()))
    return out


def build_message(domain, local, from_name, subject, body, seed, test_id, extra):
    msg = EmailMessage()
    addr = f"{local}@{domain}"
    msg["From"] = formataddr((from_name, addr))
    msg["To"] = seed
    msg["Subject"] = subject
    msg["Date"] = formatdate(localtime=True)
    msg["Message-ID"] = make_msgid(domain=domain)
    msg["X-Placement-Test-ID"] = test_id
    for k, v in extra:
        msg[k] = v
    if "<" in body and ">" in body:
        text = re.sub(r"<[^>]+>", " ", body)
        text = re.sub(r"\s+", " ", text).strip() or " "
        msg.set_content(text)
        msg.add_alternative(body, subtype="html")
    else:
        msg.set_content(body)
    return msg, addr


def smtp_connect(cfg):
    if int(cfg["port"]) == 465:
        s = smtplib.SMTP_SSL(cfg["host"], 465, timeout=30)
    else:
        s = smtplib.SMTP(cfg["host"], int(cfg["port"]), timeout=30)
        s.ehlo()
        s.starttls()
    s.ehlo()
    s.login(cfg["user"], cfg["password"])
    return s


# --------------------------------------------------------------------------
# Pre-checks (no sending needed)
# --------------------------------------------------------------------------
def txt(name):
    try:
        ans = dns.resolver.resolve(name, "TXT", lifetime=5)
        return ["".join(p.decode() for p in r.strings) for r in ans]
    except Exception:
        return []


def dnsbl(domain, zone):
    try:
        ans = dns.resolver.resolve(f"{domain}.{zone}", "A", lifetime=5)
        ip = ans[0].to_text()
        if ip.startswith("127.255.255"):
            return "inconclusive (public resolver blocked)"
        return f"LISTED ({ip})"
    except (dns.resolver.NXDOMAIN, dns.resolver.NoAnswer):
        return "clean"
    except Exception:
        return "error"


def domain_checks(domain, dkim_selector):
    spf = [t for t in txt(domain) if t.lower().startswith("v=spf1")]
    dmarc = [t for t in txt(f"_dmarc.{domain}") if t.lower().startswith("v=dmarc1")]
    policy = ""
    if dmarc:
        m = re.search(r"\bp=(\w+)", dmarc[0], re.I)
        policy = m.group(1) if m else "?"
    dkim = "skipped"
    if dkim_selector:
        dkim = "found" if txt(f"{dkim_selector}._domainkey.{domain}") else "MISSING"
    return {
        "domain": domain,
        "SPF": "found" if spf else "MISSING",
        "DMARC": f"found (p={policy})" if dmarc else "MISSING",
        "DKIM": dkim,
        "Spamhaus DBL": dnsbl(domain, "dbl.spamhaus.org"),
        "SURBL": dnsbl(domain, "multi.surbl.org"),
    }


def spam_score(subject, body, domain):
    sa = shutil.which("spamassassin")
    if not sa:
        return None
    msg, _ = build_message(domain, "hello", "Test", subject, body,
                           "seed@example.com", "TEST", [])
    try:
        p = subprocess.run([sa, "-L"], input=msg.as_bytes(),
                           capture_output=True, timeout=60)
        m = re.search(rb"score=(-?[\d.]+)", p.stdout)
        return float(m.group(1)) if m else None
    except Exception:
        return None


# --------------------------------------------------------------------------
# IMAP placement check
# --------------------------------------------------------------------------
def list_folders(imap):
    typ, data = imap.list()
    names = []
    for raw in data or []:
        if not raw:
            continue
        line = raw.decode(errors="ignore") if isinstance(raw, bytes) else str(raw)
        m = LIST_RE.match(line)
        if not m or "\\Noselect" in m["flags"]:
            continue
        names.append(m["name"].strip().strip('"'))
    return names


def auth_value(auth, key):
    m = re.search(rf"\b{key}=(\w+)", auth, re.I)
    return m.group(1).lower() if m else ""


def check_seed(host, user, password, run_id):
    """Return {test_id: dict(folder, placement, spf, dkim, dmarc)} for one seed."""
    found = {}
    imap = imaplib.IMAP4_SSL(host)
    imap.login(user, password)
    try:
        for folder in list_folders(imap):
            if FOLDER_SKIP.search(folder):
                continue
            typ, _ = imap.select(f'"{folder}"', readonly=True)
            if typ != "OK":
                continue
            typ, data = imap.search(None, "HEADER", "X-Placement-Test-ID", run_id)
            if typ != "OK" or not data or not data[0]:
                continue
            for num in data[0].split():
                typ, md = imap.fetch(
                    num,
                    "(BODY.PEEK[HEADER.FIELDS (X-PLACEMENT-TEST-ID AUTHENTICATION-RESULTS)])",
                )
                if typ != "OK" or not md or not md[0]:
                    continue
                hdr = message_from_bytes(md[0][1])
                tid = (hdr.get("X-Placement-Test-ID") or "").strip()
                if not tid or tid in found:
                    continue
                auth = " ".join(hdr.get_all("Authentication-Results") or [])
                if folder.upper() == "INBOX":
                    placement = "inbox"
                elif SPAM_RE.search(folder):
                    placement = "spam"
                else:
                    placement = "other"
                found[tid] = {
                    "folder": folder, "placement": placement,
                    "spf": auth_value(auth, "spf"),
                    "dkim": auth_value(auth, "dkim"),
                    "dmarc": auth_value(auth, "dmarc"),
                }
    finally:
        try:
            imap.logout()
        except Exception:
            pass
    return found


# --------------------------------------------------------------------------
# UI
# --------------------------------------------------------------------------
st.set_page_config(page_title="Inbox Placement Tester", layout="wide")
st.title("Inbox Placement Tester")
st.caption("Send via SMTP2GO from your domains to your own seed mailboxes, "
           "then read the seeds over IMAP to see where each test landed.")

with st.sidebar:
    st.header("SMTP2GO relay")
    smtp_cfg = {
        "host": st.text_input("Host", "mail.smtp2go.com"),
        "port": st.selectbox("Port", [587, 2525, 465]),
        "user": st.text_input("SMTP username"),
        "password": st.text_input("SMTP password", type="password"),
    }
    local_part = st.text_input("From local-part", "hello")
    throttle = st.number_input("Seconds between sends", 0.0, 60.0, 2.0, 0.5,
                               help="New SMTP2GO accounts start at 25 emails/hour.")
    daily_cap = st.number_input("Daily send cap", 1, 100000, 200)
    dkim_selector = st.text_input("DKIM selector (optional)",
                                  help="Used by the DNS pre-check, e.g. s123456")

t_setup, t_inputs, t_pre, t_send, t_check, t_results = st.tabs(
    ["1 Seeds", "2 Inputs", "3 Pre-checks", "4 Send", "5 Check", "6 Results"]
)

# ---- 1 Seeds ---------------------------------------------------------------
with t_setup:
    st.subheader("Seed mailboxes (read-only IMAP)")
    st.write("Use app passwords. Outlook/Microsoft 365 needs OAuth and is not "
             "supported here; use Gmail, Yahoo, AOL or a custom IMAP host.")
    default_seeds = pd.DataFrame(
        {"provider": ["Gmail", "Yahoo", "AOL"], "email": ["", "", ""],
         "password": ["", "", ""], "host": ["", "", ""]}
    )
    seeds_df = st.data_editor(
        default_seeds, num_rows="dynamic", use_container_width=True, key="seeds",
        column_config={
            "provider": st.column_config.SelectboxColumn("provider", options=list(IMAP_HOSTS)),
            "password": st.column_config.TextColumn("app password"),
            "host": st.column_config.TextColumn("IMAP host (for Custom)"),
        },
    )
    st.caption("Credentials stay in this browser session only and are never saved to disk.")

seeds = []
for _, r in seeds_df.iterrows():
    email_addr, pw = (r.get("email") or "").strip(), (r.get("password") or "").strip()
    if email_addr and pw:
        host = (r.get("host") or "").strip() or IMAP_HOSTS.get(r.get("provider"), "")
        seeds.append({"provider": r.get("provider"), "email": email_addr,
                      "password": pw, "host": host})

# ---- 2 Inputs --------------------------------------------------------------
with t_inputs:
    c1, c2 = st.columns(2)
    with c1:
        st.text_area("Sending domains (one per line)", key="domains", height=150)
        st.text_area("From names (one per line)", key="from_names", height=120)
        st.text_area("Subjects (one per line)", key="subjects", height=150)
        st.text_area("Extra headers applied to every mail (Name: value per line)",
                     key="extra_headers", height=100)
    with c2:
        st.text_area("Content variants (separate variants with a line of =====)",
                     key="contents_text", height=300)
        st.file_uploader("...or upload HTML/text files", type=["html", "htm", "txt"],
                         accept_multiple_files=True, key="content_files")


def get_inputs():
    contents = [c.strip() for c in re.split(r"^={5,}\s*$", st.session_state.get("contents_text", ""),
                                            flags=re.M) if c.strip()]
    for f in st.session_state.get("content_files") or []:
        contents.append(f.getvalue().decode("utf-8", errors="ignore"))
    return {
        "domains": parse_lines(st.session_state.get("domains")),
        "from_names": parse_lines(st.session_state.get("from_names")),
        "subjects": parse_lines(st.session_state.get("subjects")),
        "extra": parse_headers(st.session_state.get("extra_headers")),
        "contents": {f"C{i + 1}": c for i, c in enumerate(contents)},
    }


inp = get_inputs()
with t_inputs:
    st.info(f"{len(inp['domains'])} domains x {len(inp['from_names'])} from names x "
            f"{len(inp['subjects'])} subjects x {len(inp['contents'])} contents = "
            f"{len(inp['domains']) * len(inp['from_names']) * len(inp['subjects']) * len(inp['contents'])} combinations")

# ---- 3 Pre-checks ----------------------------------------------------------
with t_pre:
    st.write("Free local checks. Run these first to drop weak combinations before spending sends.")
    if st.button("Run pre-checks"):
        if not inp["domains"]:
            st.warning("Add domains on the Inputs tab first.")
        else:
            with st.spinner("Checking DNS and blocklists..."):
                st.session_state["dns_df"] = pd.DataFrame(
                    [domain_checks(d, dkim_selector.strip()) for d in inp["domains"]])
            if inp["contents"] and inp["subjects"]:
                if shutil.which("spamassassin"):
                    rows = []
                    for (cid, body), subj in itertools.islice(
                            itertools.product(inp["contents"].items(), inp["subjects"]), 40):
                        rows.append({"content": cid, "subject": subj,
                                     "SpamAssassin score": spam_score(subj, body, inp["domains"][0])})
                    st.session_state["sa_df"] = pd.DataFrame(rows)
                else:
                    st.session_state["sa_df"] = None
                    st.warning("SpamAssassin not found. Linux: `sudo apt install spamassassin`. "
                               "Skipping content scoring (lower score is better; 5+ is usually spam).")
    if "dns_df" in st.session_state:
        st.subheader("Domains")
        st.dataframe(st.session_state["dns_df"], use_container_width=True)
    if st.session_state.get("sa_df") is not None:
        st.subheader("Content spam scores")
        st.dataframe(st.session_state["sa_df"], use_container_width=True)

# ---- 4 Send ----------------------------------------------------------------
with t_send:
    combos = list(itertools.product(inp["domains"], inp["from_names"],
                                    inp["subjects"], inp["contents"]))
    st.write(f"{len(combos)} combinations, {len(seeds)} seed mailboxes "
             f"({len(combos) * len(seeds)} mails if all are sent).")
    ready = bool(combos and seeds and smtp_cfg["user"] and smtp_cfg["password"])
    if not ready:
        st.warning("Fill in the SMTP2GO login, at least one seed, and all inputs.")
    else:
        max_combos = max(1, int(daily_cap) // len(seeds))
        n_combos = st.slider("Combinations to test (random sample)", 1, len(combos),
                             min(len(combos), max_combos))
        total = n_combos * len(seeds)
        over = total > daily_cap
        if over:
            st.error(f"{total} mails exceeds your daily cap of {daily_cap}.")
        override = st.checkbox("Send anyway", value=False) if over else False
        st.write(f"Will send {total} mails, about {total * throttle / 60:.1f} min at the current throttle.")
        if st.button("Send test run", disabled=over and not override):
            chosen = random.sample(combos, n_combos)
            run_id = datetime.now().strftime("%m%d%H%M%S") + uuid.uuid4().hex[:3]
            con = db()
            for label, body in inp["contents"].items():
                con.execute("INSERT OR REPLACE INTO contents VALUES (?,?,?)", (run_id, label, body))
            con.commit()
            bar, status = st.progress(0.0), st.empty()
            try:
                smtp = smtp_connect(smtp_cfg)
            except Exception as e:
                st.error(f"SMTP login failed: {e}")
                st.stop()
            n = 0
            for domain, from_name, subject, cid in chosen:
                for seed in seeds:
                    n += 1
                    test_id = f"{run_id}-{n:04d}"
                    err, sent_at = None, None
                    msg, addr = build_message(domain, local_part, from_name, subject,
                                              inp["contents"][cid], seed["email"], test_id, inp["extra"])
                    try:
                        smtp.send_message(msg, from_addr=addr, to_addrs=[seed["email"]])
                        sent_at = now()
                    except Exception as e:
                        err = str(e)[:300]
                        try:
                            smtp = smtp_connect(smtp_cfg)
                        except Exception:
                            pass
                    con.execute(
                        "INSERT INTO tests(test_id,run_id,domain,from_name,subject,content_id,seed,"
                        "provider,sent_at,send_error,placement) VALUES (?,?,?,?,?,?,?,?,?,?,?)",
                        (test_id, run_id, domain, from_name, subject, cid, seed["email"],
                         seed["provider"], sent_at or now(), err, "pending" if not err else "send_failed"))
                    con.commit()
                    bar.progress(n / total)
                    status.write(f"{n}/{total} sent")
                    time.sleep(float(throttle))
            try:
                smtp.quit()
            except Exception:
                pass
            con.close()
            st.success(f"Run {run_id} sent. Wait a few minutes, then use the Check tab.")

# ---- 5 Check ---------------------------------------------------------------
with t_check:
    con = db()
    runs = [r[0] for r in con.execute(
        "SELECT run_id FROM tests GROUP BY run_id ORDER BY MAX(sent_at) DESC")]
    if not runs:
        st.info("No runs yet.")
    else:
        run_id = st.selectbox("Run", runs)
        last = con.execute("SELECT MAX(sent_at) FROM tests WHERE run_id=?", (run_id,)).fetchone()[0]
        st.caption(f"Last send in this run: {last} UTC")
        if st.button("Check inbox placement"):
            by_email = {s["email"]: s for s in seeds}
            for email_addr in [r[0] for r in con.execute(
                    "SELECT DISTINCT seed FROM tests WHERE run_id=?", (run_id,))]:
                s = by_email.get(email_addr)
                if not s:
                    st.warning(f"No credentials for {email_addr} in the Seeds tab; skipped.")
                    continue
                try:
                    with st.spinner(f"Reading {email_addr}..."):
                        found = check_seed(s["host"], s["email"], s["password"], run_id)
                except Exception as e:
                    st.error(f"{email_addr}: IMAP failed ({e})")
                    continue
                ids = [r[0] for r in con.execute(
                    "SELECT test_id FROM tests WHERE run_id=? AND seed=? AND send_error IS NULL",
                    (run_id, email_addr))]
                for tid in ids:
                    hit = found.get(tid)
                    if hit:
                        con.execute("UPDATE tests SET folder=?,placement=?,spf=?,dkim=?,dmarc=?,"
                                    "checked_at=? WHERE test_id=?",
                                    (hit["folder"], hit["placement"], hit["spf"], hit["dkim"],
                                     hit["dmarc"], now(), tid))
                    else:
                        con.execute("UPDATE tests SET folder=NULL,placement='missing',checked_at=? "
                                    "WHERE test_id=?", (now(), tid))
                con.commit()
                st.success(f"{email_addr}: {len(found)}/{len(ids)} found")
    con.close()

# ---- 6 Results -------------------------------------------------------------
with t_results:
    con = db()
    df = pd.read_sql_query("SELECT * FROM tests", con)
    cdf = pd.read_sql_query("SELECT * FROM contents", con)
    con.close()
    if df.empty:
        st.info("No data yet.")
    else:
        run_choice = st.selectbox("Run", ["All runs"] + sorted(df["run_id"].unique(), reverse=True))
        if run_choice != "All runs":
            df = df[df["run_id"] == run_choice]
        done = df[df["placement"].isin(["inbox", "spam", "other", "missing"])].copy()
        if done.empty:
            st.info("Nothing checked yet. Use the Check tab.")
        else:
            done["inbox"] = (done["placement"] == "inbox").astype(float)
            m1, m2, m3 = st.columns(3)
            m1.metric("Tests checked", len(done))
            m2.metric("Inbox rate", f"{done['inbox'].mean() * 100:.0f}%")
            m3.metric("Spam rate", f"{(done['placement'] == 'spam').mean() * 100:.0f}%")

            st.subheader("Inbox rate by domain and provider (%)")
            st.dataframe((pd.pivot_table(done, index="domain", columns="provider",
                                         values="inbox", aggfunc="mean") * 100).round(0),
                         use_container_width=True)
            for col, title in [("from_name", "From name"), ("subject", "Subject"),
                               ("content_id", "Content")]:
                st.subheader(f"Inbox rate by {title.lower()}")
                g = done.groupby(col)["inbox"].agg(["mean", "count"]).reset_index()
                g["mean"] = (g["mean"] * 100).round(0)
                st.dataframe(g.rename(columns={"mean": "inbox %", "count": "tests"}),
                             use_container_width=True)

            st.subheader("Winning combinations")
            c1, c2 = st.columns(2)
            thr = c1.slider("Minimum inbox rate (%)", 0, 100, 100)
            min_n = c2.number_input("Minimum tests per combination", 1, 100, 1)
            keys = ["domain", "from_name", "subject", "content_id"]
            win = done.groupby(keys)["inbox"].agg(["mean", "count"]).reset_index()
            win["inbox_rate"] = (win["mean"] * 100).round(0)
            win = win[(win["inbox_rate"] >= thr) & (win["count"] >= min_n)]
            win = win.rename(columns={"count": "tests"}).drop(columns="mean")
            if not cdf.empty:
                prev = cdf.assign(content_preview=cdf["body"].str.slice(0, 80))[
                    ["label", "content_preview"]].drop_duplicates("label")
                win = win.merge(prev, left_on="content_id", right_on="label", how="left").drop(columns="label")
            st.dataframe(win, use_container_width=True)
            st.write("Domains with at least one winning combination:",
                     ", ".join(sorted(win["domain"].unique())) or "none")
            st.download_button("Download winners (CSV)", win.to_csv(index=False),
                               "winning_combinations.csv", "text/csv")
            st.download_button("Download all results (CSV)", df.to_csv(index=False),
                               "all_results.csv", "text/csv")
            with st.expander("Raw results"):
                st.dataframe(df, use_container_width=True)
