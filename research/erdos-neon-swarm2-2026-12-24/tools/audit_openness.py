#!/usr/bin/env python3
"""
Reusable Prior-Art, Openness & Exact-Statement Auditor for Erdős Problems.
Covers every venue in 1337isnot1337/solved-conjectures/docs/prior-art-venues.md.

Modes:
  --mode triage : fast (~5-10s) check on solver claim (local caches + live EP/forum/proof-claims
                  + FormalConjectures + ulam.ai + DataCite + Hexagon + Palomar + arXiv + Crossref
                  + Semantic Scholar + OEIS + MathOverflow + peer 2412 + solved-conjectures).
  --mode full   : publication-grade bounded audit adding live GitHub Search (trureturing,
                  open-math-agents, formal-conjectures, TheJustinSunPrize/awards, teorth/erdosproblems,
                  personal repos "erdos <N>"), forward citations for --arxiv, conjectures.io, aixiv,
                  and optional dated Markdown receipt (--write-md).
"""
import argparse
import concurrent.futures
import datetime
import glob
import json
import os
import re
import subprocess
import sys
import time
import urllib.parse
import bs4
import requests
import yaml

BASE = "/srv/backup-usb2/work/neon-erdos-swarm2"
PEER_DIR = "/srv/backup-usb2/work/neon-erdos-2412"
CACHE_DIR = os.path.join(BASE, "cache")
VENUES_DIR = os.path.join(CACHE_DIR, "venues")
UA = {"User-Agent": "erdos-prior-art-audit/1.0 (https://github.com/1337isnot1337/solved-conjectures)"}
RESOLUTION_RE = re.compile(
    r"\b(proved|disproved|solved|resolved|counterexample|refuted|settled|already known|follows from|"
    r"proof claim|formalized proof|lean 4 proof|zenodo|hexagonmath|palomar|conjectures\.io|ulam\.ai)\b",
    re.I,
)


def now_utc():
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC")


def safe_get(url, params=None, timeout=12, method="GET"):
    try:
        fn = requests.head if method == "HEAD" else requests.get
        r = fn(url, params=params, timeout=timeout, headers=UA, allow_redirects=True)
        return r, None
    except Exception as e:
        return None, f"{type(e).__name__}: {e}"


def num_pattern(n):
    return re.compile(rf"(?i)(?:erd[oő]s[\s#_-]*|problem[\s#_-]*|ep[\s#_-]*|p){n}(?!\d)")


def check_local_exclusions_and_claims(n):
    res = {"exclusions": None, "swarm_claims": None, "problems_yaml": None}
    excl_path = os.path.join(BASE, "exclusions.json")
    if os.path.exists(excl_path):
        try:
            with open(excl_path) as f:
                data = json.load(f)
            if isinstance(data, dict):
                # Support either {"excluded": {str(n): ...}} or {str(n): ...} or {"excluded_numbers": [...]}
                if str(n) in data:
                    res["exclusions"] = data[str(n)]
                elif isinstance(data.get("excluded"), dict) and str(n) in data["excluded"]:
                    res["exclusions"] = data["excluded"][str(n)]
                elif isinstance(data.get("reasons"), dict) and str(n) in data["reasons"]:
                    res["exclusions"] = data["reasons"][str(n)]
                elif isinstance(data.get("excluded"), list) and (n in data["excluded"] or str(n) in data["excluded"]):
                    res["exclusions"] = "listed_in_exclusions"
                elif isinstance(data.get("excluded_numbers"), list) and (n in data["excluded_numbers"] or str(n) in data["excluded_numbers"]):
                    res["exclusions"] = "listed_in_exclusions"
            elif isinstance(data, list) and (n in data or str(n) in data):
                res["exclusions"] = "listed_in_exclusions"
        except Exception as e:
            res["exclusions"] = f"read_error:{e}"
    else:
        res["exclusions"] = "file_not_yet_created"

    claims_path = os.path.join(BASE, "claims", "claims.json")
    if os.path.exists(claims_path):
        try:
            with open(claims_path) as f:
                cdata = json.load(f)
            if isinstance(cdata, dict):
                res["swarm_claims"] = cdata.get(str(n)) or cdata.get("claims", {}).get(str(n))
        except Exception as e:
            res["swarm_claims"] = f"read_error:{e}"

    yaml_path = os.path.join(BASE, "erdosproblems", "data", "problems.yaml")
    if os.path.exists(yaml_path):
        try:
            with open(yaml_path) as f:
                pdata = yaml.safe_load(f)
            for item in pdata:
                if str(item.get("number")) == str(n):
                    res["problems_yaml"] = item
                    break
        except Exception as e:
            res["problems_yaml"] = f"read_error:{e}"
    return res


def check_peer_2412(n):
    """READ-ONLY check of peer session agy.d16ab83a0a266c13 in /srv/backup-usb2/work/neon-erdos-2412."""
    hits = []
    if not os.path.isdir(PEER_DIR):
        return {"status": "dir_missing", "hits": []}
    pat_file = re.compile(rf"(^|[^0-9]){n}([^0-9]|$)")
    for sub in ["sources", "coord", "problems"]:
        d = os.path.join(PEER_DIR, sub)
        if os.path.isdir(d):
            for entry in sorted(os.listdir(d)):
                if pat_file.search(entry):
                    # Ignore generic snapshot files like 156.json (coord thread) unless exact match
                    hits.append(os.path.join(sub, entry))
    for logname in ["audit.log", "sources/requests.tsv", "coord/prs.tsv"]:
        p = os.path.join(PEER_DIR, logname)
        if os.path.isfile(p):
            try:
                with open(p, errors="ignore") as f:
                    for ln in f:
                        if re.search(rf"(^|[^\d])(?:erdos[-_ #]*|dc-|hex-|pal-|arx-|fc|prior-|repos-|sc-){n}([^\d]|$)", ln, re.I):
                            hits.append(f"{logname}: {ln.strip()[:120]}")
                            if len(hits) > 25:
                                break
            except Exception:
                pass
    return {"status": "checked_readonly", "hits": hits[:25]}


def check_solved_conjectures(n, keywords):
    """Check local solved-conjectures clone (origin/main, origin/research) + cached issues & PRs."""
    out = {"dirs_main": [], "dirs_research": [], "issues": [], "pulls": [], "git_hits": []}
    repo = os.path.join(BASE, "repo")
    pat = re.compile(rf"(?i)(erd[oő]s[\s#_-]*{n}(?!\d)|problem\s*#?{n}(?!\d))")
    if os.path.isdir(repo):
        for ref, key in [("origin/main", "dirs_main"), ("origin/research", "dirs_research")]:
            try:
                tree = subprocess.check_output(
                    ["git", "-C", repo, "ls-tree", "-d", "--name-only", ref, "results", "research"],
                    text=True, stderr=subprocess.DEVNULL, timeout=10,
                )
            except Exception:
                tree = ""
            # Check subdirectories under results/ and research/
            for base_dir in ["results", "research"]:
                try:
                    sub = subprocess.check_output(
                        ["git", "-C", repo, "ls-tree", "--name-only", f"{ref}:{base_dir}"],
                        text=True, stderr=subprocess.DEVNULL, timeout=10,
                    )
                    for name in sub.splitlines():
                        if re.search(rf"(?i)(^|[^0-9])erdos[-_]*{n}([^0-9]|$)", name):
                            out[key].append(f"{base_dir}/{name}")
                except Exception:
                    pass
        # Check README.md, CONTENTS.md, HISTORY.md on origin/main & origin/research
        for ref in ["origin/main", "origin/research"]:
            try:
                gr = subprocess.check_output(
                    ["git", "-C", repo, "grep", "-inE", rf"erd[oő]s[[:space:]#_-]*{n}([^0-9]|$)", ref, "--", "README.md", "CONTENTS.md", "HISTORY.md", "docs/partial-results.md"],
                    text=True, stderr=subprocess.DEVNULL, timeout=10,
                )
                for line in gr.splitlines()[:10]:
                    out["git_hits"].append(line[:180])
            except subprocess.CalledProcessError:
                pass
            except Exception as e:
                out["git_hits"].append(f"grep_err:{e}")

    for fn, key in [("sc_issues.jsonl", "issues"), ("sc_pulls.jsonl", "pulls")]:
        p = os.path.join(CACHE_DIR, fn)
        if os.path.isfile(p):
            try:
                with open(p) as f:
                    for line in f:
                        if not line.strip():
                            continue
                        obj = json.loads(line)
                        title = obj.get("title") or ""
                        body = obj.get("body") or ""
                        matched = bool(pat.search(title) or pat.search(body[:3000]))
                        if not matched and keywords:
                            for kw in keywords:
                                if len(kw) >= 8 and kw.lower() in title.lower():
                                    matched = True
                                    break
                        if matched:
                            out[key].append({
                                "number": obj.get("number"),
                                "state": obj.get("state"),
                                "title": title,
                                "url": obj.get("html_url") or obj.get("url"),
                                "created_at": obj.get("created_at"),
                            })
            except Exception as e:
                out[key].append({"error": str(e)})
    return out


def fetch_erdosproblems_live(n):
    """Fetch live erdosproblems.com/<N>, /forum/thread/<N>, and /forum/thread/<N>/proof-claims."""
    info = {
        "url": f"https://www.erdosproblems.com/{n}",
        "forum_url": f"https://www.erdosproblems.com/forum/thread/{n}",
        "proof_claims_url": f"https://www.erdosproblems.com/forum/thread/{n}/proof-claims",
        "http_status": None,
        "problem_id_refs": "",
        "prize": "",
        "statement": "",
        "remarks": "",
        "tags": [],
        "oeis": [],
        "expositions_count": 0,
        "last_edited": "",
        "comments_count": 0,
        "proof_claims_count": 0,
        "forum_posts": [],
        "proof_claims": [],
        "resolution_signals": [],
        "links": [],
        "error": None,
    }
    r, err = safe_get(info["url"], timeout=15)
    if err or r is None or r.status_code != 200:
        info["error"] = err or f"HTTP {r.status_code if r is not None else 'None'}"
        return info
    info["http_status"] = r.status_code
    soup = bs4.BeautifulSoup(r.text, "html.parser")
    pid = soup.select_one("#problem_id")
    if pid:
        info["problem_id_refs"] = pid.get_text(" ", strip=True)
    pr = soup.select_one("#prize")
    if pr:
        info["prize"] = pr.get_text(" ", strip=True)
    cnt = soup.select_one("#content")
    if cnt:
        info["statement"] = cnt.get_text(" ", strip=True)
    add = soup.select(".problem-additional-text")
    if add:
        remarks = [a.get_text(" ", strip=True) for a in add if a.get_text(" ", strip=True) not in ("Previous Next", "Next", "Previous")]
        info["remarks"] = "\n".join(remarks)
    info["tags"] = [a.get_text(strip=True) for a in soup.select("a[href^='/tags/']")]
    info["oeis"] = sorted(set(re.findall(r"A\d{6}", r.text)))
    pinfo = soup.select_one(".problem-info")
    if pinfo:
        ptxt = pinfo.get_text(" ", strip=True)
        m = re.search(r"Expositions\s*\((\d+)\)", ptxt)
        if m:
            info["expositions_count"] = int(m.group(1))
        m = re.search(r"last edited\s+([^.\n]+)", ptxt, re.I)
        if m:
            info["last_edited"] = m.group(1).strip()
        m = re.search(r"Comments\s*\((\d+)\)", ptxt)
        if m:
            info["comments_count"] = int(m.group(1))
        m = re.search(r"Proof claims\s*\((\d+)\)", ptxt)
        if m:
            info["proof_claims_count"] = int(m.group(1))
    pb = soup.select_one(".problem-box")
    if pb:
        for a in pb.find_all("a"):
            href = a.get("href") or ""
            if href.startswith("http") and "erdosproblems.com" not in href:
                info["links"].append({"text": a.get_text(strip=True)[:80], "href": href})

    # Fetch forum thread
    rf, errf = safe_get(info["forum_url"], timeout=15)
    if rf and rf.status_code == 200:
        fsoup = bs4.BeautifulSoup(rf.text, "html.parser")
        for p in fsoup.select("li.post"):
            body = p.select_one(".post-body")
            meta = p.select_one(".post-meta")
            btxt = body.get_text(" ", strip=True) if body else p.get_text(" ", strip=True)
            mtxt = meta.get_text(" ", strip=True) if meta else ""
            ext_links = [a.get("href") for a in p.find_all("a") if (a.get("href") or "").startswith("http")]
            hits = sorted(set(m.group(0).lower() for m in RESOLUTION_RE.finditer(btxt)))
            if hits:
                info["resolution_signals"].append({"where": "forum", "meta": mtxt[:80], "signals": hits, "snippet": btxt[:300]})
            info["forum_posts"].append({"meta": mtxt[:100], "body": btxt[:1200], "links": ext_links})
        if len(info["forum_posts"]) > info["comments_count"]:
            info["comments_count"] = len(info["forum_posts"])

    # Fetch proof claims page
    rc, errc = safe_get(info["proof_claims_url"], timeout=15)
    if rc and rc.status_code == 200:
        csoup = bs4.BeautifulSoup(rc.text, "html.parser")
        for p in csoup.select("li.post"):
            body = p.select_one(".post-body")
            meta = p.select_one(".post-meta")
            btxt = body.get_text(" ", strip=True) if body else p.get_text(" ", strip=True)
            mtxt = meta.get_text(" ", strip=True) if meta else ""
            ext_links = [a.get("href") for a in p.find_all("a") if (a.get("href") or "").startswith("http")]
            info["proof_claims"].append({"meta": mtxt[:100], "body": btxt[:1200], "links": ext_links})
            info["resolution_signals"].append({"where": "proof-claims", "meta": mtxt[:80], "signals": ["proof-claim"], "snippet": btxt[:300]})
        if len(info["proof_claims"]) > info["proof_claims_count"]:
            info["proof_claims_count"] = len(info["proof_claims"])
    return info



def check_erdosledger(n):
    url = f"https://erdosledger.com/api/problems/{n}"
    r, err = safe_get(url, timeout=10)
    if err or r is None:
        return {"url": url, "status": f"error:{err}"}
    if r.status_code != 200:
        return {"url": url, "http_status": r.status_code}
    try:
        d = r.json()
        return {
            "url": url,
            "asOf": d.get("asOf"),
            "updatedAt": d.get("updatedAt"),
            "status": d.get("status"),
            "group": d.get("group"),
            "parts": d.get("parts") or [],
            "claims": [
                {
                    "title": c.get("title"),
                    "status": c.get("status"),
                    "date": c.get("date") or c.get("publishedAt"),
                    "url": c.get("url"),
                }
                for c in (d.get("claims") or [])[:15]
            ],
            "reports_count": len(d.get("reports") or []),
        }
    except Exception as e:
        return {"url": url, "status": f"parse_error:{e}"}


def check_ulam_ai(n):
    url = f"https://www.ulam.ai/research/erdos{n}.pdf"
    r, err = safe_get(url, timeout=8, method="HEAD")
    if err:
        return {"url": url, "status": f"error:{err}"}
    return {"url": url, "http_status": r.status_code, "exists": r.status_code == 200}


def check_formal_conjectures_file(n):
    try:
        out = subprocess.check_output(
            [
                "gh", "api",
                f"repos/google-deepmind/formal-conjectures/contents/FormalConjectures/ErdosProblems/{n}.lean",
                "-H", "Accept: application/vnd.github.raw",
            ],
            text=True, stderr=subprocess.PIPE, timeout=12,
        )
        cats = re.findall(r"@\[category[^\]]*\]", out)
        urls = sorted(set(re.findall(r"https?://[^\s\"')>]+", out)))
        return {"exists": True, "categories": cats, "urls": urls, "text": out[:3500]}
    except subprocess.CalledProcessError as e:
        if "404" in (e.stderr or "") or "Not Found" in (e.stderr or ""):
            return {"exists": False}
        return {"exists": None, "error": (e.stderr or str(e))[:200]}
    except Exception as e:
        return {"exists": None, "error": str(e)[:200]}


def check_datacite(n, keywords, authors):
    """Query DataCite with separate queries (NEVER mixing OR and AND per prior-art-venues.md)."""
    queries = [f'"Erdos" {n}', f'"Erdős" {n}']
    for kw in keywords[:3]:
        queries.append(kw)
    for au in authors[:2]:
        queries.append(f"creators.name:{au}")
    results = []
    seen = set()
    errors = []
    for q in queries:
        r, err = safe_get("https://api.datacite.org/dois", params={"query": q, "page[size]": 20}, timeout=12)
        if err or r is None or r.status_code != 200:
            errors.append({"query": q, "error": err or f"HTTP {r.status_code if r is not None else 'None'}"})
            continue
        try:
            d = r.json()
            total = d.get("meta", {}).get("total", 0)
            for item in d.get("data", []):
                doi = item.get("id")
                if doi in seen:
                    continue
                seen.add(doi)
                attr = item.get("attributes", {})
                titles = [t.get("title", "") for t in attr.get("titles", [])]
                creators = [c.get("name", "") for c in attr.get("creators", [])[:4]]
                prefix = doi.split("/")[0] if doi else ""
                venue = {
                    "10.5281": "Zenodo",
                    "10.6084": "figshare",
                    "10.13140": "ResearchGate",
                    "10.48550": "arXiv",
                    "10.83295": "ValencyHub",
                }.get(prefix, prefix)
                results.append({
                    "query": q,
                    "query_total": total,
                    "doi": doi,
                    "venue": venue,
                    "created": attr.get("created"),
                    "creators": creators,
                    "title": titles[0] if titles else "",
                    "url": attr.get("url") or f"https://doi.org/{doi}",
                })
        except Exception as e:
            errors.append({"query": q, "error": str(e)})
    return {"hits": results[:40], "errors": errors}


def check_hexagon(n, keywords):
    queries = [f"Erdos {n}", f"Erdős {n}"] + keywords[:2]
    hits = []
    seen = set()
    errors = []
    for q in queries:
        r, err = safe_get("https://hexagonmath.org/api/v1/works", params={"q": q, "per_page": 50}, timeout=12)
        if err or r is None or r.status_code != 200:
            errors.append({"query": q, "error": err or f"HTTP {r.status_code if r is not None else 'None'}"})
            continue
        try:
            d = r.json()
            for w in d.get("works", []):
                wid = w.get("id")
                if wid in seen:
                    continue
                seen.add(wid)
                hits.append({
                    "query": q,
                    "id": wid,
                    "createdAt": w.get("createdAt"),
                    "publishedAt": w.get("publishedAt"),
                    "title": w.get("title"),
                    "abstract": (w.get("abstract") or "")[:300],
                    "url": f"https://hexagonmath.org/api/v1/works/{wid}/source",
                })
        except Exception as e:
            errors.append({"query": q, "error": str(e)})
    return {"hits": hits[:25], "errors": errors}


def check_palomar(n, keywords):
    queries = [f"Erdos {n}", f"Erdős {n}"] + keywords[:2]
    hits = []
    seen = set()
    errors = []
    for q in queries:
        r, err = safe_get("https://data.palomar-registry.org/api/v1/results", params={"q": q}, timeout=12)
        if err or r is None or r.status_code != 200:
            errors.append({"query": q, "error": err or f"HTTP {r.status_code if r is not None else 'None'}"})
            continue
        try:
            d = r.json()
            for e in d.get("entries", []):
                eid = e.get("id")
                if eid in seen:
                    continue
                seen.add(eid)
                hits.append({
                    "query": q,
                    "id": eid,
                    "published_at": e.get("published_at"),
                    "status": e.get("status"),
                    "title": e.get("title"),
                    "abstract": (e.get("abstract") or "")[:300],
                    "url": f"https://palomar-registry.org/entry.html?id={eid}",
                })
        except Exception as e:
            errors.append({"query": q, "error": str(e)})
    return {"hits": hits[:25], "errors": errors}


def check_arxiv(n, keywords, arxiv_ids):
    hits = []
    seen = set()
    errors = []
    queries = [f'all:"Erdos" AND all:"{n}"']
    for kw in keywords[:2]:
        queries.append(f'all:"{kw}"')
    for aid in arxiv_ids[:3]:
        r, err = safe_get("https://export.arxiv.org/api/query", params={"id_list": aid}, timeout=12)
        if err or r is None or r.status_code != 200:
            errors.append({"query": f"id:{aid}", "error": err or f"HTTP {r.status_code if r is not None else 'None'}"})
            continue
        for entry in re.findall(r"<entry>(.*?)</entry>", r.text, re.S):
            eid = (re.findall(r"<id>(.*?)</id>", entry) or [""])[0]
            if eid in seen:
                continue
            seen.add(eid)
            title = re.sub(r"\s+", " ", (re.findall(r"<title>(.*?)</title>", entry, re.S) or [""])[0]).strip()
            pub = (re.findall(r"<published>(.*?)</published>", entry) or [""])[0]
            summ = re.sub(r"\s+", " ", (re.findall(r"<summary>(.*?)</summary>", entry, re.S) or [""])[0]).strip()[:350]
            hits.append({"query": f"id:{aid}", "id": eid, "published": pub, "title": title, "summary": summ})
    for q in queries:
        r, err = safe_get(
            "https://export.arxiv.org/api/query",
            params={"search_query": q, "max_results": 8, "sortBy": "submittedDate", "sortOrder": "descending"},
            timeout=12,
        )
        if err or r is None or r.status_code != 200:
            errors.append({"query": q, "error": err or f"HTTP {r.status_code if r is not None else 'None'}"})
            continue
        for entry in re.findall(r"<entry>(.*?)</entry>", r.text, re.S):
            eid = (re.findall(r"<id>(.*?)</id>", entry) or [""])[0]
            if eid in seen:
                continue
            seen.add(eid)
            title = re.sub(r"\s+", " ", (re.findall(r"<title>(.*?)</title>", entry, re.S) or [""])[0]).strip()
            pub = (re.findall(r"<published>(.*?)</published>", entry) or [""])[0]
            summ = re.sub(r"\s+", " ", (re.findall(r"<summary>(.*?)</summary>", entry, re.S) or [""])[0]).strip()[:300]
            hits.append({"query": q, "id": eid, "published": pub, "title": title, "summary": summ})
    return {"hits": hits[:25], "errors": errors}


def check_crossref(n, keywords):
    queries = [f"Erdos problem {n}"] + keywords[:2]
    hits = []
    seen = set()
    errors = []
    for q in queries:
        r, err = safe_get(
            "https://api.crossref.org/works",
            params={"query": q, "rows": 6, "mailto": "research@itsdavis.com"},
            timeout=12,
        )
        if err or r is None or r.status_code != 200:
            errors.append({"query": q, "error": err or f"HTTP {r.status_code if r is not None else 'None'}"})
            continue
        try:
            for item in r.json().get("message", {}).get("items", []):
                doi = item.get("DOI")
                if doi in seen:
                    continue
                seen.add(doi)
                title = (item.get("title") or [""])[0]
                yr = (item.get("created") or {}).get("date-time") or ""
                authors = [a.get("family", "") for a in item.get("author", [])[:3]]
                hits.append({"query": q, "doi": doi, "created": yr, "authors": authors, "title": title[:180]})
        except Exception as e:
            errors.append({"query": q, "error": str(e)})
    return {"hits": hits[:20], "errors": errors}


def check_semanticscholar(n, keywords, arxiv_ids):
    hits = []
    citations = []
    errors = []
    q = keywords[0] if keywords else f"Erdos problem {n}"
    r, err = safe_get(
        "https://api.semanticscholar.org/graph/v1/paper/search",
        params={"query": q, "limit": 8, "fields": "title,year,publicationDate,externalIds,authors"},
        timeout=10,
    )
    if err or r is None or r.status_code != 200:
        errors.append({"query": q, "error": err or f"HTTP {r.status_code if r is not None else 'None'}"})
    else:
        try:
            for p in r.json().get("data", []):
                hits.append({
                    "title": p.get("title"),
                    "date": p.get("publicationDate") or p.get("year"),
                    "externalIds": p.get("externalIds"),
                    "authors": [a.get("name") for a in (p.get("authors") or [])[:3]],
                })
        except Exception as e:
            errors.append({"query": q, "error": str(e)})
    for aid in arxiv_ids[:2]:
        r2, err2 = safe_get(
            f"https://api.semanticscholar.org/graph/v1/paper/arXiv:{aid}/citations",
            params={"fields": "title,externalIds,publicationDate,abstract", "limit": 100},
            timeout=12,
        )
        if err2 or r2 is None or r2.status_code != 200:
            errors.append({"citations_of": aid, "error": err2 or f"HTTP {r2.status_code if r2 is not None else 'None'}"})
        else:
            try:
                for c in r2.json().get("data", []):
                    cp = c.get("citingPaper") or {}
                    citations.append({
                        "citing": aid,
                        "date": cp.get("publicationDate"),
                        "title": cp.get("title"),
                        "externalIds": cp.get("externalIds"),
                        "abstract": (cp.get("abstract") or "")[:200],
                    })
            except Exception as e:
                errors.append({"citations_of": aid, "error": str(e)})
    return {"hits": hits[:15], "forward_citations": citations[:30], "errors": errors}


def check_openalex(n, keywords):
    q = keywords[0] if keywords else f"Erdos {n}"
    params = {"search": q, "per-page": 5, "mailto": "research@itsdavis.com"}
    if os.environ.get("OPENALEX_API_KEY"):
        params["api_key"] = os.environ["OPENALEX_API_KEY"]
    r, err = safe_get("https://api.openalex.org/works", params=params, timeout=10)
    if err or r is None:
        return {"status": f"error:{err}", "hits": []}
    if r.status_code != 200:
        return {"status": f"http_{r.status_code}", "note": r.text[:160], "hits": []}
    hits = []
    for w in r.json().get("results", []):
        hits.append({"id": w.get("id"), "date": w.get("publication_date"), "title": w.get("title"), "doi": w.get("doi")})
    return {"status": "ok", "hits": hits}


def check_mathoverflow(n, keywords):
    queries = [f"erdos {n}"] + keywords[:1]
    hits = []
    seen = set()
    errors = []
    for q in queries:
        r, err = safe_get(
            "https://api.stackexchange.com/2.3/search/advanced",
            params={"order": "desc", "sort": "relevance", "q": q, "site": "mathoverflow", "pagesize": 6},
            timeout=10,
        )
        if err or r is None or r.status_code != 200:
            errors.append({"query": q, "error": err or f"HTTP {r.status_code if r is not None else 'None'}"})
            continue
        try:
            for it in r.json().get("items", []):
                qid = it.get("question_id")
                if qid in seen:
                    continue
                seen.add(qid)
                hits.append({
                    "title": it.get("title"),
                    "is_answered": it.get("is_answered"),
                    "answer_count": it.get("answer_count"),
                    "link": it.get("link"),
                })
        except Exception as e:
            errors.append({"query": q, "error": str(e)})
    return {"hits": hits[:12], "errors": errors}


def check_oeis(oeis_ids):
    out = []
    for aid in oeis_ids[:5]:
        if not re.match(r"^A\d{6}$", aid):
            continue
        r, err = safe_get("https://oeis.org/search", params={"q": f"id:{aid}", "fmt": "json"}, timeout=10)
        if err or r is None or r.status_code != 200:
            out.append({"id": aid, "error": err or f"HTTP {r.status_code if r is not None else 'None'}"})
            continue
        try:
            data = r.json()
            entries = data if isinstance(data, list) else (data.get("results") or [])
            if entries:
                e = entries[0]
                out.append({
                    "id": aid,
                    "name": e.get("name"),
                    "time": e.get("time"),
                    "comments_tail": (e.get("comment") or [])[-4:],
                    "links_tail": (e.get("link") or [])[-4:],
                })
        except Exception as e:
            out.append({"id": aid, "error": str(e)})
    return out


def check_cached_venues(n, keywords):
    """Fast local search across cached static/tree/PR snapshots from refresh_prior_art_cache.py."""
    if not os.path.isdir(VENUES_DIR):
        return {"status": "cache_missing_run_refresh_prior_art_cache.py", "hits": {}}
    pat = num_pattern(n)
    pat_file = re.compile(rf"(?i)(?:erdos|ep|problem)[-_/.]*0*{n}(?!\d)|/{n}\.lean$")
    hits = {}
    kw_lowers = [k.lower() for k in keywords if len(k) >= 6]

    # 1. Text/HTML files
    for fname in ["openai_math_contents.md", "erdosproblemaday.html", "mathdiscoveries.html", "wiki_unsolved.html"]:
        p = os.path.join(VENUES_DIR, fname)
        if not os.path.isfile(p):
            continue
        try:
            txt = open(p, errors="ignore").read()
            matches = []
            for m in pat.finditer(txt):
                s = max(0, m.start() - 80)
                e = min(len(txt), m.end() + 140)
                matches.append(re.sub(r"\s+", " ", txt[s:e]))
                if len(matches) >= 6:
                    break
            for kw in kw_lowers:
                if len(matches) >= 8:
                    break
                idx = txt.lower().find(kw)
                if idx != -1:
                    s = max(0, idx - 60)
                    e = min(len(txt), idx + 160)
                    matches.append(f"[kw:{kw}] " + re.sub(r"\s+", " ", txt[s:e]))
            if matches:
                hits[fname] = matches
        except Exception as e:
            hits[fname] = [f"error:{e}"]

    # 2. Tree JSON files
    for fname in sorted(os.listdir(VENUES_DIR)):
        if not fname.endswith("_tree.json"):
            continue
        p = os.path.join(VENUES_DIR, fname)
        try:
            d = json.load(open(p))
            matched = []
            for path in d.get("paths", []):
                if pat_file.search(path) or pat.search(path):
                    matched.append(path)
                elif kw_lowers and any(kw.replace(" ", "") in path.lower().replace("-", "").replace("_", "") for kw in kw_lowers):
                    matched.append(path)
                if len(matched) >= 12:
                    break
            if matched:
                hits[fname] = matched
        except Exception as e:
            hits[fname] = [f"error:{e}"]

    # 3. GitHub list JSON files (teorth, formal_conjectures, JSP, ai_math_results releases)
    for fname in ["teorth_issues.json", "teorth_pulls.json", "formal_conjectures_pulls.json", "justin_sun_prize_pulls.json", "ai_math_results_releases.json"]:
        p = os.path.join(VENUES_DIR, fname)
        if not os.path.isfile(p):
            continue
        try:
            d = json.load(open(p))
            matched = []
            for it in d.get("items", []):
                title = (it.get("title") or it.get("name") or "")
                if pat.search(title) or re.search(rf"(?i)(^|[^\d])(?:#|/|erdos[-_ ]*){n}(?!\d)", title):
                    matched.append({
                        "number": it.get("number"),
                        "state": it.get("state"),
                        "title": title,
                        "url": it.get("html_url"),
                        "date": it.get("merged_at") or it.get("published_at") or it.get("created_at"),
                    })
                elif kw_lowers and any(kw in title.lower() for kw in kw_lowers):
                    matched.append({
                        "number": it.get("number"),
                        "state": it.get("state"),
                        "title": title,
                        "url": it.get("html_url"),
                        "date": it.get("merged_at") or it.get("published_at") or it.get("created_at"),
                    })
                if len(matched) >= 10:
                    break
            if matched:
                hits[fname] = matched
        except Exception as e:
            hits[fname] = [f"error:{e}"]

    manifest_path = os.path.join(VENUES_DIR, "manifest.json")
    refreshed_at = None
    if os.path.isfile(manifest_path):
        try:
            refreshed_at = json.load(open(manifest_path)).get("refreshed_at")
        except Exception:
            pass
    return {"status": "ok", "cache_refreshed_at": refreshed_at, "hits": hits}


def check_full_github_and_web(n, keywords):
    """Run live GitHub Search + conjectures.io + aixiv checks (full mode only to preserve GH Search quota)."""
    out = {"github_search": {}, "conjectures_io": None, "aixiv": None}
    searches = [
        ("teorth_issues", ["gh", "search", "issues", "--repo", "teorth/erdosproblems", str(n), "--limit", "10", "--json", "number,title,state,url,createdAt"]),
        ("teorth_prs", ["gh", "search", "prs", "--repo", "teorth/erdosproblems", str(n), "--limit", "10", "--json", "number,title,state,url,createdAt"]),
        ("formal_conjectures_prs", ["gh", "search", "prs", "--repo", "google-deepmind/formal-conjectures", f"Erdos {n}", "--limit", "10", "--json", "number,title,state,url,createdAt"]),
        ("open_math_agents_prs", ["gh", "search", "prs", "--repo", "lefttosolve2/open-math-agents", f"Erdos {n}", "--limit", "10", "--json", "number,title,state,url,createdAt"]),
        ("trureturing_issues", ["gh", "search", "issues", "--repo", "the-omega-institute/trureturing", f"Erdos {n}", "--limit", "10", "--json", "number,title,state,url,createdAt"]),
        ("trureturing_prs", ["gh", "search", "prs", "--repo", "the-omega-institute/trureturing", f"Erdos {n}", "--limit", "10", "--json", "number,title,state,url,createdAt"]),
        ("jsp_prs", ["gh", "search", "prs", "--repo", "TheJustinSunPrize/awards", f"Erdos {n}", "--limit", "10", "--json", "number,title,state,url,createdAt"]),
        ("personal_repos_space", ["gh", "search", "repos", f"erdos {n}", "--limit", "15", "--json", "fullName,description,url,createdAt,pushedAt"]),
        ("personal_repos_compact", ["gh", "search", "repos", f"erdos{n}", "--limit", "10", "--json", "fullName,description,url,createdAt,pushedAt"]),
    ]
    for label, cmd in searches:
        try:
            raw = subprocess.check_output(cmd, text=True, stderr=subprocess.PIPE, timeout=15)
            out["github_search"][label] = json.loads(raw)
        except Exception as e:
            out["github_search"][label] = {"error": str(e)[:200]}
        time.sleep(0.35)

    # Conjectures.io short probe
    r, err = safe_get("https://conjectures.io/results", timeout=8)
    if err or r is None:
        out["conjectures_io"] = {"status": f"unreachable_or_timeout:{err}"}
    else:
        found = bool(num_pattern(n).search(r.text))
        out["conjectures_io"] = {"http_status": r.status_code, "mentions_problem": found}

    # aixiv.online probe
    r2, err2 = safe_get("https://aixiv.online", timeout=8)
    if err2 or r2 is None:
        out["aixiv"] = {"status": f"unreachable:{err2}"}
    else:
        found2 = bool(num_pattern(n).search(r2.text))
        out["aixiv"] = {"http_status": r2.status_code, "mentions_problem_on_index": found2}
    return out


def compute_flags(report):
    flags = []
    loc = report.get("local") or {}
    sc = report.get("solved_conjectures") or {}
    ep = report.get("erdosproblems_live") or {}
    fc = report.get("formal_conjectures_file") or {}
    peer = report.get("peer_2412") or {}
    ulam = report.get("ulam_ai") or {}
    el = report.get("erdosledger") or {}

    if loc.get("exclusions") not in (None, "file_not_yet_created"):
        flags.append("IN_EXCLUSIONS_JSON")
    if sc.get("dirs_main") or sc.get("dirs_research") or sc.get("issues") or sc.get("pulls"):
        flags.append("SOLVED_CONJECTURES_OVERLAP")
    if peer.get("hits"):
        flags.append("PEER_2412_COLLISION")
    if loc.get("swarm_claims"):
        flags.append("SWARM_CLAIMED")
    py = loc.get("problems_yaml")
    if isinstance(py, dict):
        st = (py.get("status") or {}).get("state", "")
        if st and st.lower() != "open":
            flags.append(f"YAML_STATUS_{st.upper()}")
    if ep.get("proof_claims_count", 0) > 0 or ep.get("proof_claims"):
        flags.append("LIVE_PROOF_CLAIMS_PRESENT")
    if ep.get("expositions_count", 0) > 0:
        flags.append("LIVE_EXPOSITIONS_PRESENT")
    if ep.get("resolution_signals"):
        flags.append("FORUM_RESOLUTION_SIGNALS")
    if el.get("status") and str(el.get("status")).lower() != "open" and not str(el.get("status")).startswith("error"):
        flags.append(f"ERDOSLEDGER_STATUS_{str(el.get('status')).upper()}")
    if ulam.get("exists"):
        flags.append("ULAM_PDF_EXISTS")
    if fc.get("exists") and any("solved" in c.lower() for c in fc.get("categories", [])):
        flags.append("FORMAL_CONJECTURES_HAS_SOLVED_DECL")
    for k, label in [("hexagon", "HEXAGON_HITS"), ("palomar", "PALOMAR_HITS"), ("datacite", "DATACITE_HITS")]:
        d = report.get(k) or {}
        if d.get("hits"):
            flags.append(f"{label}({len(d['hits'])})")
        elif d.get("error"):
            flags.append(f"{k.upper()}_ERR")
    return flags


def render_markdown(report):
    n = report["problem"]
    ep = report.get("erdosproblems_live") or {}
    loc = report.get("local") or {}
    py = loc.get("problems_yaml") or {}
    if not isinstance(py, dict):
        py = {}
    sc = report.get("solved_conjectures") or {}
    peer = report.get("peer_2412") or {}
    el = report.get("erdosledger") or {}
    ulam = report.get("ulam_ai") or {}
    fc = report.get("formal_conjectures_file") or {}
    dc = report.get("datacite") or {}
    hx = report.get("hexagon") or {}
    pl = report.get("palomar") or {}
    ax = report.get("arxiv") or {}
    cr = report.get("crossref") or {}
    s2 = report.get("semanticscholar") or {}
    oa = report.get("openalex") or {}
    mo = report.get("mathoverflow") or {}
    cv = report.get("cached_venues") or {}

    lines = [
        f"# Bounded Prior-Resolution & Openness Audit — Erdős Problem #{n}",
        "",
        f"- **Audit timestamp:** {report['audited_at']}",
        f"- **Mode:** `{report['mode']}`",
        f"- **Automated risk flags:** {', '.join(f'`{x}`' for x in report['flags']) if report['flags'] else 'None'}",
        f"- **Primary page:** {ep.get('url', f'https://www.erdosproblems.com/{n}')} (error=`{ep.get('error')}`)",
        f"- **Forum thread:** {ep.get('forum_url', f'https://www.erdosproblems.com/forum/thread/{n}')} (comments: {ep.get('comments_count', 0)})",
        f"- **Proof claims:** {ep.get('proof_claims_url', f'https://www.erdosproblems.com/forum/thread/{n}/proof-claims')} (claims: {ep.get('proof_claims_count', 0)})",
        f"- **problems.yaml status:** `{(py.get('status') or {}).get('state', 'unknown')}` (updated `{(py.get('status') or {}).get('last_update', 'n/a')}`), prize `{py.get('prize', ep.get('prize', 'n/a'))}`, tags `{py.get('tags', ep.get('tags', []))}`",
        "",
        "## Exact Problem Statement & Primary References",
        "",
        f"- **References:** {ep.get('problem_id_refs') or 'n/a'}",
        f"- **Statement:** {ep.get('statement') or 'n/a'}",
        f"- **Remarks:** {ep.get('remarks') or 'n/a'}",
        f"- **Expositions:** {ep.get('expositions_count', 0)} · **Last edited:** {ep.get('last_edited') or 'n/a'} · **OEIS:** {', '.join(ep.get('oeis') or ['none'])}",
        "",
        "## Repository, Swarm & Peer Collision Checks",
        "",
        f"- **`exclusions.json`:** `{loc.get('exclusions')}`",
        f"- **`claims/claims.json`:** `{loc.get('swarm_claims')}`",
        f"- **Peer session `agy.d16ab83a0a266c13` (`/srv/backup-usb2/work/neon-erdos-2412`, read-only):** {len(peer.get('hits', []))} hit(s): `{peer.get('hits', [])[:8]}`",
        f"- **`1337isnot1337/solved-conjectures`:** main dirs={sc.get('dirs_main', [])}, research dirs={sc.get('dirs_research', [])}, issues={len(sc.get('issues', []))}, pulls={len(sc.get('pulls', []))}",
    ]
    for it in sc.get("issues", [])[:8]:
        lines.append(f"  - Issue #{it.get('number')} ({it.get('state')}): {it.get('title')} ({it.get('url')})")
    for it in sc.get("pulls", [])[:8]:
        lines.append(f"  - PR #{it.get('number')} ({it.get('state')}): {it.get('title')} ({it.get('url')})")

    lines += ["", "## Live Forum Comments & Proof Claims", ""]
    if not ep.get("forum_posts") and not ep.get("proof_claims"):
        lines.append("- No forum comments and no proof claims found on live `erdosproblems.com`.")
    for p in ep.get("proof_claims", []):
        lines.append(f"- **[PROOF CLAIM]** ({p.get('meta','')}): {p.get('body','')[:450]}")
    for p in ep.get("forum_posts", [])[:15]:
        lines.append(f"- **[COMMENT]** ({p.get('meta','')}): {p.get('body','')[:450]}")

    lines += ["", "## Venue-by-Venue Prior-Art Screen (`docs/prior-art-venues.md`)", ""]
    lines.append(f"- **Erdős Ledger (`{el.get('url', f'https://erdosledger.com/api/problems/{n}')}`):** status=`{el.get('status', el.get('error'))}` group=`{el.get('group')}` asOf=`{el.get('asOf')}` parts={len(el.get('parts', []))} claims={len(el.get('claims', []))}")
    for pt in (el.get("parts") or [])[:6]:
        lines.append(f"  - Part `{pt.get('name')}` (`{pt.get('status')}`): {(pt.get('summary') or '')[:220]}")
    for cl in (el.get("claims") or [])[:8]:
        lines.append(f"  - Claim (`{cl.get('status')}`, `{cl.get('date')}`): {cl.get('title')} ({cl.get('url')})")

    lines.append(f"- **ulam.ai PDF (`{ulam.get('url', f'https://www.ulam.ai/research/erdos{n}.pdf')}`):** `{ulam}`")
    lines.append(f"- **`google-deepmind/formal-conjectures` (`{n}.lean`):** exists=`{fc.get('exists')}`, categories=`{fc.get('categories', [])}`, urls=`{fc.get('urls', [])}`, error=`{fc.get('error')}`")

    lines.append(f"- **DataCite (Zenodo / figshare 10.6084 / ResearchGate 10.13140 / arXiv 10.48550 / Valency 10.83295):** {len(dc.get('hits', []))} hit(s), errors={len(dc.get('errors', []))}, top_error=`{dc.get('error')}`")
    for h in dc.get("hits", [])[:12]:
        lines.append(f"  - [{h.get('venue')}] `{h.get('doi')}` (created `{h.get('created')}`) — {h.get('title')} — {h.get('creators')} ({h.get('url')})")

    lines.append(f"- **Hexagonmath:** {len(hx.get('hits', []))} hit(s), errors={len(hx.get('errors', []))}, top_error=`{hx.get('error')}`")
    for h in hx.get("hits", [])[:8]:
        lines.append(f"  - `{h.get('id')}` (created `{h.get('createdAt')}`) — {h.get('title')} ({h.get('url')})")

    lines.append(f"- **Palomar Registry:** {len(pl.get('hits', []))} hit(s), errors={len(pl.get('errors', []))}, top_error=`{pl.get('error')}`")
    for h in pl.get("hits", [])[:8]:
        lines.append(f"  - `{h.get('id')}` (`{h.get('published_at')}`, `{h.get('status')}`) — {h.get('title')} ({h.get('url')})")

    lines.append(f"- **arXiv API:** {len(ax.get('hits', []))} hit(s), errors={len(ax.get('errors', []))}, top_error=`{ax.get('error')}`")
    for h in ax.get("hits", [])[:8]:
        lines.append(f"  - `{h.get('published')}` {h.get('id')} — {h.get('title')}")

    lines.append(f"- **Crossref:** {len(cr.get('hits', []))} hit(s), errors={len(cr.get('errors', []))}, top_error=`{cr.get('error')}`")
    for h in cr.get("hits", [])[:6]:
        lines.append(f"  - `{h.get('doi')}` (`{h.get('created')}`) {h.get('authors')} — {h.get('title')}")

    lines.append(f"- **Semantic Scholar:** {len(s2.get('hits', []))} search hit(s), {len(s2.get('forward_citations', []))} forward citation(s), errors={len(s2.get('errors', []))}, top_error=`{s2.get('error')}`")
    for h in s2.get("hits", [])[:6]:
        lines.append(f"  - `{h.get('date')}` {h.get('authors')} — {h.get('title')} ({h.get('externalIds')})")

    lines.append(f"- **OpenAlex:** status=`{oa.get('status', oa.get('error'))}` {(oa.get('note') or '')[:100]} (hits={len(oa.get('hits', []))})")
    lines.append(f"- **MathOverflow:** {len(mo.get('hits', []))} hit(s), errors={len(mo.get('errors', []))}, top_error=`{mo.get('error')}`")
    for h in mo.get("hits", [])[:5]:
        lines.append(f"  - {h.get('title')} (answered={h.get('is_answered')}, {h.get('link')})")

    if report.get("oeis"):
        lines.append(f"- **OEIS linked entries:** {len(report['oeis'])}")
        for o in report["oeis"]:
            lines.append(f"  - `{o.get('id')}` (updated `{o.get('time')}`): {o.get('name')} {o.get('error', '')}")

    lines.append(f"- **Cached venue registries (refreshed `{cv.get('cache_refreshed_at')}`):** {len(cv.get('hits', {}))} venue(s) with hits")
    for vname, vhits in (cv.get("hits") or {}).items():
        lines.append(f"  - `{vname}`: {str(vhits)[:350]}")

    if report.get("full_mode"):
        fm = report["full_mode"]
        lines.append(f"- **Conjectures.io:** `{fm.get('conjectures_io')}`")
        lines.append(f"- **aiXiv:** `{fm.get('aixiv')}`")
        lines.append("- **Live GitHub Searches (full mode):**")
        for k, v in (fm.get("github_search") or {}).items():
            cnt = len(v) if isinstance(v, list) else "err"
            lines.append(f"  - `{k}` ({cnt}): {str(v)[:350]}")

    lines += [
        "",
        "## Auditor Notes & Scope Limits",
        "",
        "- Automated checks cover every venue listed in `docs/prior-art-venues.md`, with explicit recording of any rate-limited, timed-out, or unreachable endpoints (e.g., OpenAlex daily IP quota, `conjectures.io` timeouts).",
        "- Every hit above must be manually inspected by the auditor for exact-statement equivalence, hidden quantifiers, or stronger-theorem implication before issuing `[OPEN-VERIFIED]`.",
        "",
    ]
    return "\n".join(lines)


def main():
    ap = argparse.ArgumentParser(description="Audit openness & prior art for an Erdős problem.")
    ap.add_argument("problem", type=int, help="Erdős problem number")
    ap.add_argument("--mode", choices=["triage", "full"], default="triage")
    ap.add_argument("--keywords", default="", help="Semicolon-separated domain/object keywords")
    ap.add_argument("--authors", default="", help="Semicolon-separated author surnames")
    ap.add_argument("--arxiv", default="", help="Semicolon-separated arXiv IDs for metadata & forward citations")
    ap.add_argument("--write-md", default="", help="Write dated Markdown receipt to this path (plus raw JSON alongside)")
    ap.add_argument("--json", action="store_true", help="Print raw JSON to stdout instead of Markdown summary")
    args = ap.parse_args()

    n = args.problem
    keywords = [x.strip() for x in args.keywords.split(";") if x.strip()]
    authors = [x.strip() for x in args.authors.split(";") if x.strip()]
    arxiv_ids = [x.strip() for x in args.arxiv.split(";") if x.strip()]

    report = {
        "problem": n,
        "mode": args.mode,
        "audited_at": now_utc(),
        "keywords": keywords,
        "authors": authors,
        "arxiv_ids": arxiv_ids,
    }

    # Instant local checks
    report["local"] = check_local_exclusions_and_claims(n)
    report["peer_2412"] = check_peer_2412(n)
    report["solved_conjectures"] = check_solved_conjectures(n, keywords)
    report["cached_venues"] = check_cached_venues(n, keywords)

    # Parallel live API checks
    with concurrent.futures.ThreadPoolExecutor(max_workers=9) as ex:
        futs = {
            "erdosproblems_live": ex.submit(fetch_erdosproblems_live, n),
            "erdosledger": ex.submit(check_erdosledger, n),
            "ulam_ai": ex.submit(check_ulam_ai, n),
            "formal_conjectures_file": ex.submit(check_formal_conjectures_file, n),
            "datacite": ex.submit(check_datacite, n, keywords, authors),
            "hexagon": ex.submit(check_hexagon, n, keywords),
            "palomar": ex.submit(check_palomar, n, keywords),
            "arxiv": ex.submit(check_arxiv, n, keywords, arxiv_ids),
            "crossref": ex.submit(check_crossref, n, keywords),
            "semanticscholar": ex.submit(check_semanticscholar, n, keywords, arxiv_ids),
            "openalex": ex.submit(check_openalex, n, keywords),
            "mathoverflow": ex.submit(check_mathoverflow, n, keywords),
        }
        for k, f in futs.items():
            try:
                report[k] = f.result(timeout=55)
            except Exception as e:
                report[k] = {"hits": [], "errors": [{"error": f"{type(e).__name__}: {e}"}], "error": f"{type(e).__name__}: {e}"}

    # OEIS lookup using IDs found on live page or problems.yaml
    oeis_ids = list(report.get("erdosproblems_live", {}).get("oeis") or [])
    py = report["local"].get("problems_yaml")
    if isinstance(py, dict) and isinstance(py.get("oeis"), list):
        for oid in py["oeis"]:
            if isinstance(oid, str) and re.match(r"^A\d{6}$", oid) and oid not in oeis_ids:
                oeis_ids.append(oid)
    report["oeis"] = check_oeis(oeis_ids) if oeis_ids else []

    if args.mode == "full":
        report["full_mode"] = check_full_github_and_web(n, keywords)

    report["flags"] = compute_flags(report)
    md = render_markdown(report)

    if args.write_md:
        os.makedirs(os.path.dirname(os.path.abspath(args.write_md)), exist_ok=True)
        with open(args.write_md, "w") as f:
            f.write(md)
        raw_path = os.path.splitext(args.write_md)[0] + "_raw.json"
        with open(raw_path, "w") as f:
            json.dump(report, f, indent=2, default=str)

    if args.json:
        print(json.dumps(report, indent=2, default=str))
    else:
        print(md)


if __name__ == "__main__":
    main()
