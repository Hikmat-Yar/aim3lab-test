#!/usr/bin/env python3
"""Update Prof. Shah's papers and citations from his Google Scholar profile, for approval.

Google Scholar blocks automated requests, so the profile is read through SerpAPI
(serpapi.com), using the repository secret SERPAPI_KEY. Nothing is published
directly: the workflow puts the changes in a pull request, and the website
changes only when it is merged (Merge = agree, Close = disagree).

What is updated
  * professor.html: Citations, h-index, i10-index, the Journal Articles and
    Conference Papers counts, the "as of" date and the "Latest Publications" list
    (between the scholar:papers markers).
  * data/publications.json: every journal article new on Scholar (Journals page).
    Each journal paper gets a quartile (Q1-Q4): Q1 if its journal is listed under
    "q1_journals" (JCR), otherwise the SJR Best Quartile from SCImago
    (scimagojr.com), downloaded at every check. If SCImago cannot be reached,
    the quartiles already on the website are kept.
  * data/conferences.json: every conference paper new on Scholar (Conferences page).
    Books, preprints, theses and patents are only listed in the approval request.
    Papers are never removed. A DOI link is looked up on Crossref when possible.
  * data/highlighted.json: the "cited" count of each paper.
  * data/scholar.json: the last approved Scholar numbers and the papers seen, so
    the next check can say what is new.
Everything else on the site is left as it is.
"""
import csv
import difflib
import io
import hashlib
import json
import os
import re
import sys
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
from datetime import date
from html import escape
from pathlib import Path

SCHOLAR_USER = "NFs0EPsAAAAJ"
ON_PROFESSOR_PAGE = 8
ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data" / "publications.json"
HIGHLIGHTED = ROOT / "data" / "highlighted.json"
CONFERENCES = ROOT / "data" / "conferences.json"
SNAPSHOT = ROOT / "data" / "scholar.json"
PAGE = ROOT / "professor.html"
NOT_A_PAPER = re.compile(r"(author correction|correction|corrigendum|erratum|retract)", re.I)
METRICS = ["citations", "h_index", "i10_index"]
LABELS = {"citations": "Citations", "h_index": "h-index", "i10_index": "i10-index"}
COUNT_LABELS = {"journal": "Journal Articles", "conference": "Conference Papers"}
CONFERENCE = re.compile(r"conference|proceedings|symposium|workshop|congress|\bconf\b|\bicm\w*\b|colloquium|convention|\bsummit\b", re.I)
BOOK = re.compile(r"\bbook\b|chapter|crc press|chapman|springer nature|^springer$|^elsevier$|^wiley$|taylor & francis|^cambridge scholars|\bpress\b|\bedition\b", re.I)
OTHER = re.compile(r"arxiv|ssrn|research square|preprints?\b|techrxiv|biorxiv|medrxiv|\bthesis\b|dissertation|patent|^\s*$", re.I)


def classify(venue):
    """journal, conference or other (books, preprints, theses, patents, no venue)."""
    v = venue or ""
    if OTHER.search(v):
        return "other"
    if CONFERENCE.search(v):
        return "conference"
    if BOOK.search(v):
        return "other"
    return "journal"


# ---------------------------------------------------------------- helpers (also used by update_highlighted.py)
def key(text):
    text = unicodedata.normalize("NFKD", str(text).lower().replace("&", "and"))
    return re.sub(r"[^a-z0-9]", "", text)


def same_paper(a, b):
    a, b = key(a), key(b)
    n = min(len(a), len(b))
    if n > 40 and a[:n] == b[:n]:  # Scholar shortens long titles
        return True
    return difflib.SequenceMatcher(None, a, b).ratio() > 0.9


def clean_venue(venue, year=None):
    """Scholar ends the venue with the year ("..., 181, 2016"); the website adds the year itself."""
    venue = (venue or "").strip()
    m = re.search(r",\s*((?:19|20)\d{2})$", venue)
    if m and (year is None or str(year) == m.group(1)):
        venue = venue[:m.start()].rstrip(" ,")
    return venue


def journal(venue):
    """Journal name without volume and pages, as js/publications.js shows it."""
    return re.sub(r"\s*[\d(].*$", "", venue or "").strip(" ,")


def get_json(url, headers=None, timeout=90):
    req = urllib.request.Request(url, headers={"User-Agent": "aim3lab.github.io updater", **(headers or {})})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return json.load(r)


# ---------------------------------------------------------------- Google Scholar via SerpAPI
def scholar_profile():
    key_ = (os.environ.get("SERPAPI_KEY") or "").strip().strip('"').strip("'")
    if not key_:
        raise SystemExit("The SERPAPI_KEY secret is not set, so Google Scholar could not be read. Nothing was changed.")
    metrics, articles, start = {}, [], 0
    while True:
        q = urllib.parse.urlencode({"engine": "google_scholar_author", "author_id": SCHOLAR_USER, "hl": "en",
                                    "sort": "pubdate", "num": 100, "start": start, "api_key": key_})
        try:
            js = get_json("https://serpapi.com/search.json?" + q)
        except urllib.error.HTTPError as ex:
            if ex.code == 401:
                raise SystemExit("SerpAPI did not accept the key (401 Unauthorized). Copy the key again from "
                                 "https://serpapi.com/manage-api-key and update the SERPAPI_KEY secret. Nothing was changed.")
            if ex.code == 429:
                raise SystemExit("SerpAPI's monthly search limit is used up. Nothing was changed; it works again next month.")
            raise SystemExit(f"SerpAPI returned HTTP {ex.code}. Nothing was changed.")
        if "error" in js:
            raise SystemExit(f"SerpAPI: {js['error']}. Nothing was changed.")
        if start == 0:
            for row in js["cited_by"]["table"]:
                for k, v in row.items():
                    vals = list(v.values())
                    metrics[k], metrics[k + "_since"] = int(vals[0]), int(vals[1])
        page = js.get("articles") or []
        for a in page:
            cid = a.get("citation_id", "")
            articles.append({"title": " ".join((a.get("title") or "").split()),
                             "authors": a.get("authors", ""), "venue": clean_venue(a.get("publication", ""), a.get("year")),
                             "year": int(a["year"]) if str(a.get("year", "")).isdigit() else None,
                             "cited": int((a.get("cited_by") or {}).get("value") or 0),
                             "id": cid.split(":", 1)[1] if ":" in cid else cid})
        if len(page) < 100 or start >= 2000:
            break
        start += 100
    if not metrics or not articles:
        raise SystemExit("Google Scholar returned no data. Nothing was changed.")
    return metrics, [a for a in articles if a["title"]]


def find_doi(title):
    """DOI link for a new paper from Crossref, or None (best effort)."""
    try:
        time.sleep(0.5)
        q = urllib.parse.urlencode({"query.bibliographic": title, "query.author": "Shah", "rows": 5})
        for item in get_json("https://api.crossref.org/works?" + q, timeout=60)["message"]["items"]:
            names = [f"{a.get('given', '')} {a.get('family', '')}".lower() for a in item.get("author", [])]
            if item.get("title") and same_paper(item["title"][0], title) and any("shah" in n for n in names):
                return "https://doi.org/" + item["DOI"]
    except Exception:  # noqa: BLE001
        pass
    return None


# ---------------------------------------------------------------- journal quartiles (SCImago)
SCIMAGO = "https://www.scimagojr.com/journalrank.php?out=xls"
SCIMAGO_FILE = ROOT / "data" / "scimagojr.csv"   # optional copy, downloaded by hand from scimagojr.com
BROWSER = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0 Safari/537.36"
SJR_SOURCE = ""


def scimago_quartiles():
    """{journal key: 'Q1'..'Q4'}: from SCImago directly, else from data/scimagojr.csv, else None."""
    global SJR_SOURCE
    attempts = []
    try:   # 1. Python download
        req = urllib.request.Request(SCIMAGO, headers={
            "User-Agent": BROWSER, "Accept": "text/csv,application/vnd.ms-excel,*/*",
            "Accept-Language": "en-US,en;q=0.9", "Referer": "https://www.scimagojr.com/journalrank.php"})
        with urllib.request.urlopen(req, timeout=180) as r:
            attempts.append(("SCImago website", r.read().decode("utf-8-sig", errors="replace")))
    except Exception as ex:  # noqa: BLE001
        print(f"SCImago download refused ({ex}).")
    if not attempts:
        try:   # 2. curl, which some sites treat differently
            import subprocess
            out = subprocess.run(["curl", "-sSL", "--max-time", "180", "-A", BROWSER,
                                  "-e", "https://www.scimagojr.com/journalrank.php", SCIMAGO],
                                 capture_output=True, timeout=200)
            if out.returncode == 0:
                attempts.append(("SCImago website", out.stdout.decode("utf-8-sig", errors="replace")))
            else:
                print("SCImago download with curl failed:", out.stderr.decode(errors="replace")[:200])
        except Exception as ex:  # noqa: BLE001
            print(f"SCImago download with curl failed ({ex}).")
    if SCIMAGO_FILE.exists():   # 3. the copy kept in the repository
        attempts.append(("data/scimagojr.csv", SCIMAGO_FILE.read_text("utf-8-sig", errors="replace")))
    for source, text in attempts:
        table = parse_scimago(text)
        if table:
            SJR_SOURCE = source
            print(f"Journal quartiles from {source}: {len(table)} journals.")
            return table
        print(f"{source} did not contain the SCImago journal list.")
    print("No SCImago journal list available; keeping the quartiles already on the website.")
    return None


def parse_scimago(text):
    first = text.split("\n", 1)[0]
    rows = csv.DictReader(io.StringIO(text), delimiter=";" if first.count(";") > first.count(",") else ",")
    out = {}
    for row in rows:
        q = (row.get("SJR Best Quartile") or "").strip()
        title = (row.get("Title") or "").strip()
        if title and re.fullmatch(r"Q[1-4]", q) and (row.get("Type") or "journal").strip().lower() in ("journal", "trade journal", ""):
            out.setdefault(key(title), q)
    if len(out) < 1000:
        return None
    return out


def quartile_of(venue, q1_keys, sjr):
    j = key(journal(venue))
    if not j:
        return None
    if j in q1_keys:
        return "Q1"
    if sjr is None:
        return None
    if j in sjr:
        return sjr[j]
    if (venue or "").rstrip().endswith("…") and len(j) > 15:  # Scholar shortened the journal name
        found = {q for k, q in sjr.items() if k.startswith(j)}
        if len(found) == 1:
            return found.pop()
    return None


# ---------------------------------------------------------------- matching
class Index:
    """Finds a Scholar article among existing entries: by Scholar id, exact title, then a close title."""

    def __init__(self, papers):
        self.papers = papers
        self.by_id = {p["id"]: p for p in papers if p.get("id")}
        self.by_key = {key(p["title"]): p for p in papers}

    def find(self, a):
        if a["id"] and a["id"] in self.by_id:
            return self.by_id[a["id"]]
        k = key(a["title"])
        if k in self.by_key:
            return self.by_key[k]
        for p in self.papers:
            if a["year"] and p.get("year") and abs(int(p["year"]) - a["year"]) > 1:
                continue
            pk = key(p["title"])
            n = min(len(k), len(pk))
            if n > 40 and k[:n] == pk[:n]:
                return p
            if abs(len(k) - len(pk)) < 0.2 * max(len(k), len(pk)) and \
                    difflib.SequenceMatcher(None, k, pk).quick_ratio() > 0.9 and same_paper(k, pk):
                return p
        return None


# ---------------------------------------------------------------- writers (same formats as before)
def write_publications(data):
    lines = lambda items: ",\n".join(json.dumps(i, ensure_ascii=False) for i in items)
    DATA.write_text('{\n"q1_journals": [\n' + lines(data["q1_journals"])
                    + '\n],\n"top10_journals": [\n' + lines(data["top10_journals"])
                    + '\n],\n"papers": [\n' + lines(data["papers"]) + "\n]\n}\n", "utf-8")


def write_conferences(papers):
    CONFERENCES.write_text('{\n"papers": [\n' + ",\n".join(json.dumps(p, ensure_ascii=False) for p in papers)
                           + "\n]\n}\n", "utf-8")


def write_highlighted(papers):
    HIGHLIGHTED.write_text("[\n" + ",\n".join(json.dumps(p, ensure_ascii=False) for p in papers) + "\n]\n", "utf-8")


def paper_html(p):
    link = p.get("doi") or ("https://scholar.google.com/citations?view_op=view_citation&hl=en"
                            f"&user={SCHOLAR_USER}&citation_for_view={SCHOLAR_USER}:{p.get('id', '')}")
    return (
        '                        <li class="scholar-paper">\n'
        f'                            <a href="{escape(link)}" target="_blank" rel="noopener">{escape(p["title"])}</a>\n'
        f'                            <span class="scholar-authors">{escape(p["authors"])}</span>\n'
        f'                            <span class="scholar-venue">{escape(p["venue"])} &middot; {p["year"]}</span>\n'
        "                        </li>"
    )


def page_metrics(html):
    out = {}
    for k, label in LABELS.items():
        m = re.search(r'<div class="stat-number">([^<]*)</div>\s*<div class="stat-label">' + re.escape(label) + "</div>", html)
        out[k] = int(re.sub(r"\D", "", m.group(1))) if m and re.sub(r"\D", "", m.group(1)) else None
    return out


def update_page(html, metrics, papers, today, counts=None):
    for k, label in LABELS.items():
        html, n = re.subn(r'(<div class="stat-number">)[^<]*(</div>\s*<div class="stat-label">' + re.escape(label) + "</div>)",
                          lambda m: f"{m[1]}{metrics[k]:,}{m[2]}", html)
        if n != 1:
            raise SystemExit(f"professor.html: the {label} box was not found. Nothing was changed.")
    for k, label in COUNT_LABELS.items():
        if counts and counts.get(k):
            html = re.sub(r'(<div class="stat-number">)[^<]*(</div>\s*<div class="stat-label">' + re.escape(label) + "</div>)",
                          lambda m: f"{m[1]}{counts[k]:,}{m[2]}", html, count=1)
    html = html.replace('<h5 class="scholar-heading">Latest Q1 Publications</h5>',
                        '<h5 class="scholar-heading">Latest Publications</h5>')
    block = "\n".join(map(paper_html, papers[:ON_PROFESSOR_PAGE]))
    html, n = re.subn(r"(<!-- scholar:papers -->).*?(<!-- /scholar:papers -->)",
                      lambda m: f"{m[1]}\n{block}\n                        {m[2]}", html, flags=re.S)
    if n != 1:
        raise SystemExit("professor.html: the scholar:papers markers are missing. Nothing was changed.")
    html = re.sub(r"(Google Scholar</a>,\s*as of )[A-Z][a-z]+ \d{1,2}, \d{4}(\.)",
                  lambda m: f"{m[1]}{today:%B} {today.day}, {today.year}{m[2]}", html, count=1)
    return html


# ---------------------------------------------------------------- main
def output(**kw):
    gh = os.environ.get("GITHUB_OUTPUT")
    if gh:
        with open(gh, "a", encoding="utf-8") as f:
            for k, v in kw.items():
                f.write(f"{k}={v}\n")
    print(kw)


def main():
    metrics, articles = scholar_profile()
    print(f"Google Scholar: {len(articles)} papers, {metrics.get('citations')} citations.")

    data = json.loads(DATA.read_text("utf-8"))
    highlighted = json.loads(HIGHLIGHTED.read_text("utf-8"))
    html = PAGE.read_text("utf-8")
    snap = json.loads(SNAPSHOT.read_text("utf-8")) if SNAPSHOT.exists() else {}
    first_run = not snap.get("seen")
    seen = set(snap.get("seen", []))
    old_metrics = {k: (snap.get(k) if snap.get(k) is not None else page_metrics(html).get(k)) for k in METRICS}

    # 1. new papers -> Journals or Conferences list
    confs = json.loads(CONFERENCES.read_text("utf-8")) if CONFERENCES.exists() else {"papers": []}
    index = Index(data["papers"] + confs["papers"])
    added = {"journal": [], "conference": []}
    other = []
    for a in articles:
        if NOT_A_PAPER.match(a["title"]) or index.find(a):
            continue
        kind = classify(a["venue"])
        if kind == "other" or not a["year"]:
            if not first_run and a["id"] not in seen:
                other.append(a)
            continue
        p = {"title": a["title"], "authors": a["authors"], "venue": a["venue"], "year": a["year"], "id": a["id"]}
        added[kind].append(p)
        index = Index(added["journal"] + added["conference"] + data["papers"] + confs["papers"])
    if len(added["journal"]) + len(added["conference"]) <= 60:   # DOI links (Crossref) for a normal week's new papers
        for p in added["journal"] + added["conference"]:
            doi = find_doi(p["title"])
            if doi:
                p["doi"] = doi
    by_year = lambda items: sorted(items, key=lambda p: -int(p["year"]))  # new ones first within a year
    papers = by_year(added["journal"] + data["papers"])
    conf_papers = by_year(added["conference"] + confs["papers"])
    n_added = len(added["journal"]) + len(added["conference"])

    # 1a. remove a repeated year from venues already on the website
    venue_fixes = 0
    for p in papers + conf_papers:
        v = clean_venue(p.get("venue", ""), p.get("year"))
        if v != p.get("venue"):
            p["venue"], venue_fixes = v, venue_fixes + 1

    # 1b. journal quartiles
    q1_keys = {key(j) for j in data["q1_journals"]}
    sjr = scimago_quartiles()
    quartile_changes, no_quartile = 0, set()
    for p in papers:
        q = quartile_of(p["venue"], q1_keys, sjr)
        if q is None and sjr is None:
            continue                     # SCImago unreachable: keep what is there
        if q is None:
            no_quartile.add(journal(p["venue"]))
        if p.get("quartile") != q:
            if q:
                p["quartile"] = q
            else:
                p.pop("quartile", None)
            quartile_changes += 1

    # 2. citation counts on the Highlighted list
    hindex, cite_changes = Index(highlighted), 0
    by_paper = {}
    for a in articles:
        p = hindex.find(a)
        if p is not None and id(p) not in by_paper:
            by_paper[id(p)] = a
    for p in highlighted:
        a = by_paper.get(id(p))
        if a and p.get("cited") != a["cited"]:
            p["cited"], cite_changes = a["cited"], cite_changes + 1

    metrics_changed = any(metrics.get(k) != old_metrics.get(k) for k in METRICS)
    if not (n_added or cite_changes or metrics_changed or quartile_changes or venue_fixes or first_run):
        print("The website already matches Google Scholar.")
        output(changed="false", fingerprint="")
        return

    core = json.dumps({"m": {k: metrics.get(k) for k in METRICS}, "added": sorted(p["title"] for p in added["journal"] + added["conference"]),
                       "cited": sorted((p["title"], p.get("cited")) for p in highlighted),
                       "q": sorted((p["title"], p.get("quartile") or "") for p in papers),
                       "v": venue_fixes}, sort_keys=True)
    fingerprint = hashlib.sha1(core.encode()).hexdigest()[:12]

    # write everything
    today = date.today()
    data["papers"] = papers
    write_publications(data)
    write_conferences(conf_papers)
    write_highlighted(highlighted)
    latest = by_year(papers + conf_papers)
    counts = {"journal": len(papers), "conference": len(conf_papers)}
    PAGE.write_text(update_page(html, metrics, latest, today, counts), "utf-8")
    SNAPSHOT.write_text(json.dumps({"updated": today.isoformat(), "scholar_user": SCHOLAR_USER,
                                    **{k: metrics.get(k) for k in metrics},
                                    "seen": sorted({a["id"] for a in articles if a["id"]})}, indent=1) + "\n", "utf-8")

    # request text
    lines = ["### Google Scholar has new information for the website", "",
             "| | Website now | Google Scholar |", "|---|---|---|"]
    for k in METRICS:
        a, b = old_metrics.get(k), metrics.get(k)
        lines.append(f"| {LABELS[k]} | {a if a is not None else '—'} | {b}{' **(changed)**' if a != b else ''} |")
    for kind, title in (("journal", "New journal papers"), ("conference", "New conference papers")):
        items = added[kind]
        if items:
            lines += ["", f"**{title} to add ({len(items)}):**"] + \
                     [f"- {p['title']} — *{p['venue']}*, {p['year']}" for p in items[:40]] + \
                     ([f"- … and {len(items) - 40} more (see *Files changed*)"] if len(items) > 40 else [])
    if not n_added:
        lines += ["", "No new papers."]
    if cite_changes:
        lines += ["", f"**Highlighted papers with new citation counts:** {cite_changes}"]
    if venue_fixes:
        lines += ["", f"**Repeated year removed from the journal/conference name:** {venue_fixes} papers"]
    if quartile_changes:
        lines += ["", f"**Journal quartiles set or changed (JCR Q1 list, otherwise SCImago):** {quartile_changes} papers"]
    if sjr is None:
        lines += ["", "*SCImago could not be reached this time, so journal quartiles were left as they are. "
                  "To fix this for the whole year: on https://www.scimagojr.com/journalrank.php click **Download data**, "
                  "rename the file to `scimagojr.csv` and upload it into the `data` folder.*"]
    elif SJR_SOURCE:
        lines += ["", f"*Journal quartiles: JCR Q1 list, then SCImago ({SJR_SOURCE}).*"]
    elif no_quartile:
        lines += ["", f"*{len(no_quartile)} journal(s) have no quartile in SCImago, so their papers show no Q badge.*"]
    if other:
        lines += ["", f"**New on Scholar but not on a list page** — books, preprints, theses or no journal ({len(other)}):"] + \
                 [f"- {a['title']} — *{a['venue'] or 'no journal'}*, {a['year'] or ''}" for a in other[:15]]
    if first_run:
        lines += ["", "*First check with Google Scholar: from now on, each request lists what is new since the last approved one.*"]
    lines += ["", "---", "**Agree?** Click **Merge pull request** → **Confirm merge**. The website updates within about 10 minutes.",
              "**Disagree?** Click **Close pull request**. Nothing changes, and this same update is not asked again.",
              "", f"<!-- fingerprint: {fingerprint} -->"]
    Path(os.environ.get("SUMMARY_FILE", "scholar_summary.md")).write_text("\n".join(lines), "utf-8")
    output(changed="true", fingerprint=fingerprint,
           title=f"Google Scholar update: {metrics['citations']:,} citations, h-index {metrics['h_index']}"
                 + (f", {n_added} new paper{'s' if n_added != 1 else ''}" if n_added else ""))
    print(f"{len(added['journal'])} new journal and {len(added['conference'])} new conference papers; "
          f"{cite_changes} highlighted citation counts changed.")


if __name__ == "__main__":
    main()
