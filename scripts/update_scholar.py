#!/usr/bin/env python3
"""Update Prof. Shah's papers and citations from his Google Scholar profile, for approval.

Google Scholar blocks automated requests, so the profile is read through SerpAPI
(serpapi.com), using the repository secret SERPAPI_KEY. Nothing is published
directly: the workflow puts the changes in a pull request, and the website
changes only when it is merged (Merge = agree, Close = disagree).

What is updated
  * professor.html: Citations, h-index, i10-index, the "as of" date and the
    "Latest Q1 Publications" list (between the scholar:papers markers).
  * data/publications.json: papers new on Scholar are added if their journal is
    listed under "q1_journals" (edit that list when journal rankings change).
    Papers are never removed. A DOI link is looked up on Crossref when possible.
  * data/highlighted.json: the "cited" count of each paper.
  * data/scholar.json: the last approved Scholar numbers and the papers seen, so
    the next check can say what is new.
Everything else on the site is left as it is.
"""
import difflib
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
SNAPSHOT = ROOT / "data" / "scholar.json"
PAGE = ROOT / "professor.html"
NOT_A_PAPER = re.compile(r"(author correction|correction|corrigendum|erratum|retract)", re.I)
METRICS = ["citations", "h_index", "i10_index"]
LABELS = {"citations": "Citations", "h_index": "h-index", "i10_index": "i10-index"}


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
                             "authors": a.get("authors", ""), "venue": a.get("publication", ""),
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


def in_q1(venue, q1_keys):
    j = key(journal(venue))
    if not j:
        return False
    if j in q1_keys:
        return True
    if (venue or "").rstrip().endswith("…"):  # Scholar shortened the journal name
        return any(q.startswith(j) for q in q1_keys if len(j) > 15)
    return False


# ---------------------------------------------------------------- writers (same formats as before)
def write_publications(data):
    lines = lambda items: ",\n".join(json.dumps(i, ensure_ascii=False) for i in items)
    DATA.write_text('{\n"q1_journals": [\n' + lines(data["q1_journals"])
                    + '\n],\n"top10_journals": [\n' + lines(data["top10_journals"])
                    + '\n],\n"papers": [\n' + lines(data["papers"]) + "\n]\n}\n", "utf-8")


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


def update_page(html, metrics, papers, today):
    for k, label in LABELS.items():
        html, n = re.subn(r'(<div class="stat-number">)[^<]*(</div>\s*<div class="stat-label">' + re.escape(label) + "</div>)",
                          lambda m: f"{m[1]}{metrics[k]:,}{m[2]}", html)
        if n != 1:
            raise SystemExit(f"professor.html: the {label} box was not found. Nothing was changed.")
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

    # 1. new papers -> the Q1 list
    q1_keys = {key(j) for j in data["q1_journals"]}
    index = Index(data["papers"])
    added, not_q1 = [], []
    for a in articles:
        if index.find(a) or NOT_A_PAPER.match(a["title"]):
            continue
        if a["year"] and in_q1(a["venue"], q1_keys):
            p = {"title": a["title"], "authors": a["authors"], "venue": a["venue"], "year": a["year"], "id": a["id"]}
            added.append(p)
            index = Index(added + data["papers"])
        elif not first_run and a["id"] not in seen:
            not_q1.append(a)
    for p in added:
        doi = find_doi(p["title"])
        if doi:
            p["doi"] = doi
    papers = sorted(added + data["papers"], key=lambda p: -int(p["year"]))  # new ones first within a year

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
    if not (added or cite_changes or metrics_changed or first_run):
        print("The website already matches Google Scholar.")
        output(changed="false", fingerprint="")
        return

    core = json.dumps({"m": {k: metrics.get(k) for k in METRICS}, "added": sorted(p["title"] for p in added),
                       "cited": sorted((p["title"], p.get("cited")) for p in highlighted)}, sort_keys=True)
    fingerprint = hashlib.sha1(core.encode()).hexdigest()[:12]

    # write everything
    today = date.today()
    data["papers"] = papers
    write_publications(data)
    write_highlighted(highlighted)
    PAGE.write_text(update_page(html, metrics, papers, today), "utf-8")
    SNAPSHOT.write_text(json.dumps({"updated": today.isoformat(), "scholar_user": SCHOLAR_USER,
                                    **{k: metrics.get(k) for k in metrics},
                                    "seen": sorted({a["id"] for a in articles if a["id"]})}, indent=1) + "\n", "utf-8")

    # request text
    lines = ["### Google Scholar has new information for the website", "",
             "| | Website now | Google Scholar |", "|---|---|---|"]
    for k in METRICS:
        a, b = old_metrics.get(k), metrics.get(k)
        lines.append(f"| {LABELS[k]} | {a if a is not None else '—'} | {b}{' **(changed)**' if a != b else ''} |")
    if added:
        lines += ["", f"**New Q1 papers to add ({len(added)}):**"] + \
                 [f"- {p['title']} — *{p['venue']}*, {p['year']}" for p in added[:40]] + \
                 ([f"- … and {len(added) - 40} more (see *Files changed*)"] if len(added) > 40 else [])
    else:
        lines += ["", "No new Q1 papers."]
    if cite_changes:
        lines += ["", f"**Highlighted papers with new citation counts:** {cite_changes}"]
    if not_q1:
        lines += ["", f"**New on Scholar but not added** — journal not in the Q1 list ({len(not_q1)}):"] + \
                 [f"- {a['title']} — *{a['venue'] or 'no journal'}*, {a['year'] or ''}" for a in not_q1[:15]] + \
                 ["", "*If one of these journals is Q1, add its name to `q1_journals` in data/publications.json; the paper is added at the next check.*"]
    if first_run:
        lines += ["", "*First check with Google Scholar: from now on, each request lists what is new since the last approved one.*"]
    lines += ["", "---", "**Agree?** Click **Merge pull request** → **Confirm merge**. The website updates within about 10 minutes.",
              "**Disagree?** Click **Close pull request**. Nothing changes, and this same update is not asked again.",
              "", f"<!-- fingerprint: {fingerprint} -->"]
    Path(os.environ.get("SUMMARY_FILE", "scholar_summary.md")).write_text("\n".join(lines), "utf-8")
    output(changed="true", fingerprint=fingerprint,
           title=f"Google Scholar update: {metrics['citations']:,} citations, h-index {metrics['h_index']}"
                 + (f", {len(added)} new Q1 paper{'s' if len(added) != 1 else ''}" if added else ""))
    print(f"{len(added)} new Q1 papers; {cite_changes} highlighted citation counts changed.")


if __name__ == "__main__":
    main()
