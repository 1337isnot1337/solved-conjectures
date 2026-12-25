#!/usr/bin/env python3
"""
Refresh lightweight local caches of static/tree/index prior-art venues
listed in solved-conjectures/docs/prior-art-venues.md.

Uses GitHub REST API (5,000 req/hr, NOT Search API 30/min) + plain HTTP,
writing atomically under /srv/backup-usb2/work/neon-erdos-swarm2/cache/venues/.
"""
import datetime
import fcntl
import json
import os
import subprocess
import sys
import tempfile
import requests

BASE = "/srv/backup-usb2/work/neon-erdos-swarm2"
CACHE_DIR = os.path.join(BASE, "cache", "venues")
LOCK_PATH = os.path.join(BASE, "cache", ".venues_refresh.lock")
UA = {"User-Agent": "erdos-prior-art-audit/1.0"}


def atomic_write(path, content_bytes):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=os.path.dirname(path), prefix=".tmp_")
    try:
        with os.fdopen(fd, "wb") as f:
            f.write(content_bytes)
        os.chmod(tmp, 0o664)
        os.replace(tmp, path)
    except Exception:
        if os.path.exists(tmp):
            os.unlink(tmp)
        raise


def fetch_url(url, out_name, timeout=25):
    try:
        r = requests.get(url, timeout=timeout, headers=UA)
        if r.status_code == 200:
            atomic_write(os.path.join(CACHE_DIR, out_name), r.content)
            return {"status": "ok", "bytes": len(r.content), "url": url}
        return {"status": f"http_{r.status_code}", "url": url}
    except Exception as e:
        return {"status": f"error:{type(e).__name__}:{e}", "url": url}


def gh_api(endpoint, paginate=False, timeout=30):
    cmd = ["gh", "api", endpoint]
    if paginate:
        cmd.append("--paginate")
    out = subprocess.check_output(cmd, text=True, stderr=subprocess.PIPE, timeout=timeout)
    return out


def fetch_gh_tree(repo, branch, out_name):
    try:
        raw = gh_api(f"repos/{repo}/git/trees/{branch}?recursive=1", timeout=45)
        data = json.loads(raw)
        paths = [item["path"] for item in data.get("tree", []) if item.get("type") == "blob"]
        payload = {
            "repo": repo,
            "branch": branch,
            "sha": data.get("sha"),
            "truncated": data.get("truncated", False),
            "fetched_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "paths": paths,
        }
        atomic_write(os.path.join(CACHE_DIR, out_name), json.dumps(payload).encode("utf-8"))
        return {"status": "ok", "count": len(paths), "truncated": payload["truncated"]}
    except Exception as e:
        return {"status": f"error:{type(e).__name__}:{str(e)[:180]}"}


def fetch_gh_list(endpoint, out_name, max_pages=5):
    """Fetch paginated GitHub REST list endpoint up to max_pages (100/page)."""
    items = []
    try:
        for page in range(1, max_pages + 1):
            sep = "&" if "?" in endpoint else "?"
            raw = gh_api(f"{endpoint}{sep}per_page=100&page={page}", timeout=30)
            batch = json.loads(raw)
            if not isinstance(batch, list) or not batch:
                break
            for it in batch:
                items.append({
                    "number": it.get("number"),
                    "state": it.get("state"),
                    "title": it.get("title"),
                    "html_url": it.get("html_url"),
                    "created_at": it.get("created_at"),
                    "updated_at": it.get("updated_at"),
                    "merged_at": it.get("merged_at"),
                    "pull_request": bool(it.get("pull_request")),
                    "tag_name": it.get("tag_name"),
                    "published_at": it.get("published_at"),
                    "name": it.get("name"),
                })
            if len(batch) < 100:
                break
        payload = {
            "endpoint": endpoint,
            "fetched_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "items": items,
        }
        atomic_write(os.path.join(CACHE_DIR, out_name), json.dumps(payload).encode("utf-8"))
        return {"status": "ok", "count": len(items)}
    except Exception as e:
        return {"status": f"error:{type(e).__name__}:{str(e)[:180]}"}


def main():
    os.makedirs(CACHE_DIR, exist_ok=True)
    with open(LOCK_PATH, "w") as lf:
        fcntl.flock(lf, fcntl.LOCK_EX)
        manifest = {
            "refreshed_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "results": {},
        }
        # 1. Static web & raw GitHub catalogs
        web_targets = [
            ("openai_math_contents.md", "https://raw.githubusercontent.com/openai/math/main/CONTENTS.md"),
            ("erdosproblemaday.html", "https://erdosproblemaday.com"),
            ("mathdiscoveries.html", "https://mathdiscoveries.org"),
            ("wiki_unsolved.html", "https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics"),
        ]
        for fname, url in web_targets:
            manifest["results"][fname] = fetch_url(url, fname)

        # 2. GitHub repo file trees (REST API, 1 call each)
        tree_targets = [
            ("formal_conjectures_tree.json", "google-deepmind/formal-conjectures", "main"),
            ("open_math_agents_tree.json", "lefttosolve2/open-math-agents", "main"),
            ("principia_tree.json", "PrincipiaMathOrg/math-solutions", "main"),
            ("trureturing_dev_tree.json", "the-omega-institute/trureturing", "dev"),
            ("formalpedia_tree.json", "prove2me/formalpedia", "main"),
            ("ai_math_results_tree.json", "LeeMarshall1113/ai-math-results", "main"),
            ("open_problems_catalog_tree.json", "10m-u/open-problems-catalog", "main"),
            ("count_ex_machina_tree.json", "suvrit/count-ex-machina", "main"),
            ("graph_conjectures_tree.json", "graph-theory-AI/graph-conjectures", "main"),
            ("graph_llm_proofs_tree.json", "graph-theory-AI/Graph-Theory-LLM-Proofs", "main"),
        ]
        for fname, repo, branch in tree_targets:
            manifest["results"][fname] = fetch_gh_tree(repo, branch, fname)

        # 3. GitHub REST issue/PR/release snapshots
        list_targets = [
            ("teorth_issues.json", "repos/teorth/erdosproblems/issues?state=all&sort=updated&direction=desc", 5),
            ("teorth_pulls.json", "repos/teorth/erdosproblems/pulls?state=all&sort=updated&direction=desc", 5),
            ("formal_conjectures_pulls.json", "repos/google-deepmind/formal-conjectures/pulls?state=open&sort=updated&direction=desc", 5),
            ("justin_sun_prize_pulls.json", "repos/TheJustinSunPrize/awards/pulls?state=all&sort=updated&direction=desc", 5),
            ("ai_math_results_releases.json", "repos/LeeMarshall1113/ai-math-results/releases", 2),
        ]
        for fname, ep, pages in list_targets:
            manifest["results"][fname] = fetch_gh_list(ep, fname, max_pages=pages)

        atomic_write(os.path.join(CACHE_DIR, "manifest.json"), json.dumps(manifest, indent=2).encode("utf-8"))
        print(json.dumps(manifest, indent=2))


if __name__ == "__main__":
    main()
