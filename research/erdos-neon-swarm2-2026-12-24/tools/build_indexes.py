#!/usr/bin/env python3
import json
import os
import re
import subprocess
from collections import defaultdict
from datetime import datetime, timezone
from pathlib import Path
import yaml

BASE = Path("/srv/backup-usb2/work/neon-erdos-swarm2")
REPO = BASE / "repo"
EP_YAML = BASE / "erdosproblems" / "data" / "problems.yaml"
PEER_DIR = Path("/srv/backup-usb2/work/neon-erdos-2412")
ISSUES_JSONL = BASE / "cache" / "sc_issues.jsonl"
PULLS_JSONL = BASE / "cache" / "sc_pulls.jsonl"

with EP_YAML.open("r", encoding="utf-8") as f:
    probs = yaml.safe_load(f)

valid_nums = {int(p["number"]) for p in probs}
prob_by_num = {int(p["number"]): p for p in probs}

def git_out(*args):
    r = subprocess.run(["git", "-C", str(REPO), *args], capture_output=True, text=True, check=False)
    return r.stdout

main_sha = git_out("rev-parse", "origin/main").strip()
research_sha = git_out("rev-parse", "origin/research").strip()
ep_sha = subprocess.run(
    ["git", "-C", str(BASE / "erdosproblems"), "rev-parse", "HEAD"],
    capture_output=True, text=True, check=True
).stdout.strip()

excluded = defaultdict(list)
cat_sets = defaultdict(set)

def add_excl(n: int, category: str, reason: str):
    if n not in valid_nums:
        return
    cat_sets[category].add(n)
    if reason not in excluded[n]:
        excluded[n].append(reason)

def extract_erdos_from_text(text: str):
    nums = set()
    for m in re.finditer(r'erdosproblems\.com/(\d+)', text, re.I):
        n = int(m.group(1))
        if n in valid_nums:
            nums.add(n)
    for m in re.finditer(r'\berdos[-_](\d+)\b', text, re.I):
        n = int(m.group(1))
        if n in valid_nums:
            nums.add(n)
    # Strict text match (avoiding "Erdős dot 3", "Erdős–Tuza Problem 1", "Erdős 2-coloring", etc.)
    for m in re.finditer(
        r'\bErd[oőö]s(?:[’\']s)?\s+(?:[Pp]roblem\s+)?#?(\d+)\b'
        r'(?!\s*-(?:color|uniform|graph|regular|part|dim|tuple|set|edge|cycle|path|connected|tree|factor|sum|term|step|way|point|line|plane|cube|ball|sphere))',
        text
    ):
        n = int(m.group(1))
        if n in valid_nums:
            nums.add(n)
    for m in re.finditer(r'\bErd[oőö]s[–—-][A-Z][a-zA-Zéáíóúőűčšž]+\s+#?(\d+)\b', text):
        n = int(m.group(1))
        if n in valid_nums and n >= 10:
            nums.add(n)
    return nums

OPEN_STATES = {"open", "falsifiable", "verifiable", "decidable"}

# 1. problems.yaml non-open (keep open (Lean), falsifiable (Lean), decidable (Lean), etc. excluded)
for n, p in prob_by_num.items():
    st = (p.get("status") or {}).get("state") or ""
    inf = (p.get("informal_status") or {}).get("state") or ""
    frm = (p.get("formal_status") or {}).get("state") or ""
    if st not in OPEN_STATES or inf not in OPEN_STATES or frm == "Lean":
        add_excl(n, "problems_yaml_non_open", f"problems_yaml:status={st}|informal={inf}|formal={frm}")
        if st == "open (Lean)" or (inf in OPEN_STATES and frm == "Lean"):
            cat_sets["problems_yaml_open_lean"].add(n)

# 2. solved-conjectures origin/main and origin/research
def scan_repo_ref(ref: str, cat: str, dirs_to_check):
    # Check directory names
    for sub in dirs_to_check:
        out = git_out("ls-tree", "--name-only", f"{ref}:{sub}")
        for name in out.splitlines():
            m = re.match(r'^erdos-(\d+)(?:-(\d+))?(?:-|$)', name, re.I)
            if m:
                n1 = int(m.group(1))
                add_excl(n1, cat, f"{ref}:{sub}/{name}")
                # Special handling for pair dir erdos-1095-1100-* (avoid false match like erdos-1142-105-problem)
                if m.group(2) and name == "erdos-1095-1100-sharper-bounds":
                    add_excl(int(m.group(2)), cat, f"{ref}:{sub}/{name}")
    # Check README.md and CONTENTS.md
    for fname in ("README.md", "CONTENTS.md"):
        txt = git_out("show", f"{ref}:{fname}")
        for n in extract_erdos_from_text(txt):
            add_excl(n, cat, f"{ref}:{fname}")
    # Check erdosproblems.com/<N> URLs across results/ and research/
    paths = [p for p in (*dirs_to_check, "README.md", "CONTENTS.md")]
    out = git_out("grep", "-nE", r"erdosproblems\.com/[0-9]+", ref, "--", *paths)
    for line in out.splitlines():
        # format: origin/main:results/.../README.md:12:...
        parts = line.split(":", 3)
        if len(parts) >= 4:
            fpath = parts[1]
            content = parts[3]
            for m in re.finditer(r'erdosproblems\.com/(\d+)', content, re.I):
                n = int(m.group(1))
                add_excl(n, cat, f"{ref}:{fpath}")

scan_repo_ref("origin/main", "repo_main", ["results"])
scan_repo_ref("origin/research", "repo_research", ["results", "research"])

# 3. GitHub issues and PRs of 1337isnot1337/solved-conjectures
pulls = {}
with PULLS_JSONL.open("r", encoding="utf-8") as f:
    for line in f:
        p = json.loads(line)
        pulls[p["number"]] = p

issue_count = 0
with ISSUES_JSONL.open("r", encoding="utf-8") as f:
    for line in f:
        iss = json.loads(line)
        issue_count += 1
        inum = iss["number"]
        kind = "PR" if iss.get("is_pr") else "issue"
        state = iss.get("state", "unknown")
        head_ref = pulls[inum].get("head_ref", "") if inum in pulls else ""
        blob = "\n".join([iss.get("title") or "", head_ref, iss.get("body") or ""])
        for n in extract_erdos_from_text(blob):
            add_excl(n, "github_issues_prs", f"github_{kind}:#{inum}({state})")

# 4. Peer session agy.d16ab83a0a266c13 (READ-ONLY scan of /srv/backup-usb2/work/neon-erdos-2412)
peer_nums = set()
peer_evidence = defaultdict(list)
if PEER_DIR.is_dir():
    # Scan top-level scripts/notes (excluding repo/ and coord/ which are repo mirrors/issue dumps)
    for item in sorted(PEER_DIR.iterdir()):
        if item.name in ("repo", "coord"):
            continue
        if item.is_file():
            try:
                txt = item.read_text(encoding="utf-8", errors="ignore")
            except Exception:
                continue
            # Check explicit dict keys in method.py or for-loop lists in acquire.sh
            if item.name == "method.py":
                for m in re.finditer(r'[\{,]\s*(\d+)\s*:\s*\(', txt):
                    n = int(m.group(1))
                    if n in valid_nums:
                        peer_nums.add(n)
                        peer_evidence[n].append("peer:neon-erdos-2412/method.py")
            elif item.name == "acquire.sh":
                for m in re.finditer(r'for\s+n\s+in\s+([0-9 ]+);', txt):
                    for tok in m.group(1).split():
                        n = int(tok)
                        if n in valid_nums:
                            peer_nums.add(n)
                            peer_evidence[n].append("peer:neon-erdos-2412/acquire.sh")
            else:
                for n in extract_erdos_from_text(txt):
                    peer_nums.add(n)
                    peer_evidence[n].append(f"peer:neon-erdos-2412/{item.name}")
        elif item.is_dir():
            if item.name == "sources":
                for sub in sorted(item.iterdir()):
                    m = re.match(r'^(?:arx|dc|fc|hex|oa|pal|prior|repos|sc|ulam)[-_]?(\d+)\.', sub.name)
                    if m:
                        n = int(m.group(1))
                        if n in valid_nums:
                            peer_nums.add(n)
                            peer_evidence[n].append(f"peer:neon-erdos-2412/sources/{sub.name}")
            else:
                # Any problem subdirs the peer creates later
                for m in re.finditer(r'(\d+)', item.name):
                    n = int(m.group(1))
                    if n in valid_nums:
                        peer_nums.add(n)
                        peer_evidence[n].append(f"peer:neon-erdos-2412/{item.name}/")

for n in sorted(peer_nums):
    ev = sorted(set(peer_evidence[n]))[:3]
    add_excl(n, "peer_neon_erdos_2412", "; ".join(ev))

# 5. Live erdosledger.com sweeps (2026-12-24) from cache/pa1/ and cache/pa2/
ledger_status_map = {}
ledger_pa2_ex = BASE / "cache" / "pa2" / "erdosledger_exclusions.json"
ledger_sources = [
    BASE / "cache" / "pa2" / "erdosledger_1_600.json",
    BASE / "cache" / "pa2" / "erdosledger_601plus.json",
    BASE / "cache" / "pa2" / "erdosledger_finitary19.json",
    BASE / "cache" / "pa1" / "erdosledger_1_600_plus_finitary.json",
]

# First ingest curated settled & claimed_full from pa2/erdosledger_exclusions.json
if ledger_pa2_ex.is_file():
    ex_l = json.loads(ledger_pa2_ex.read_text(encoding="utf-8"))
    for k, reason in (ex_l.get("settled") or {}).items():
        if str(k).isdigit():
            n = int(k)
            add_excl(n, "erdosledger_settled", str(reason))
            ledger_status_map[n] = "settled"
    for k, reason in (ex_l.get("claimed_full") or {}).items():
        if str(k).isdigit():
            n = int(k)
            add_excl(n, "erdosledger_claimed_full", str(reason))
            ledger_status_map[n] = "claimed"
    for k, reason in (ex_l.get("partial_other") or {}).items():
        if str(k).isdigit():
            ledger_status_map.setdefault(int(k), "partial")
    for n in (ex_l.get("clean_open_ids") or []):
        ledger_status_map.setdefault(int(n), "open")

# Cross-check raw records across pa1 + pa2 caches (catches full-claimed via parts like #598, #672, #686, #856, #1156, #1170)
for lf in ledger_sources:
    if not lf.is_file():
        continue
    raw = json.loads(lf.read_text(encoding="utf-8"))
    recs = raw.get("records") if isinstance(raw, dict) and isinstance(raw.get("records"), dict) else raw
    if not isinstance(recs, dict):
        continue
    for k, v in recs.items():
        if not str(k).isdigit() or not isinstance(v, dict):
            continue
        n = int(k)
        st = (v.get("ledger_status") or v.get("status") or "").lower()
        grp = (v.get("ledger_group") or v.get("group") or "").lower()
        parts = v.get("parts") or []
        claims = v.get("claims") or []
        if grp == "settled" or st in ("proved", "disproved", "solved", "independent"):
            add_excl(n, "erdosledger_settled", f"erdosledger:{st or grp} (2026-12-24)")
            ledger_status_map[n] = "settled"
        elif grp == "claimed" or st == "claimed":
            # Exclude if any full-scope unrejected claim exists OR Overall is Claimed OR all listed parts are non-Open
            has_full_claim = any(
                (c.get("scope") == "full" and c.get("status") not in ("rejected", "withdrawn", "retracted"))
                for c in claims if isinstance(c, dict)
            )
            part_statuses = [str(pt.get("status", "")).lower() for pt in parts if isinstance(pt, dict)]
            has_open_part = any(ps == "open" for ps in part_statuses)
            overall_claimed = any(
                str(pt.get("name", "")).lower() == "overall" and str(pt.get("status", "")).lower() == "claimed"
                for pt in parts if isinstance(pt, dict)
            )
            all_parts_claimed_or_settled = bool(part_statuses) and not has_open_part
            if has_full_claim or overall_claimed or all_parts_claimed_or_settled:
                summary = ""
                if parts and isinstance(parts[0], dict):
                    summary = str(parts[0].get("summary", ""))[:120]
                add_excl(n, "erdosledger_claimed_full", f"erdosledger:claimed ({summary or 'full claim pending'})")
                ledger_status_map[n] = "claimed"
        elif st == "partial":
            if ledger_status_map.get(n) not in ("settled", "claimed"):
                ledger_status_map[n] = "partial"
        elif st == "open":
            ledger_status_map.setdefault(n, "open")

now = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

# Open candidates = status in {open, falsifiable, verifiable, decidable} (unformalized solution) AND not in excluded
open_yaml_nums = {
    n for n, p in prob_by_num.items()
    if (p.get("status") or {}).get("state") in OPEN_STATES
    and (p.get("informal_status") or {}).get("state") in OPEN_STATES
    and (p.get("formal_status") or {}).get("state") != "Lean"
}

def band_for(n: int) -> str:
    if n <= 1100:
        lo = ((n - 1) // 100) * 100 + 1
        hi = lo + 99
        return f"{lo}-{hi}"
    return "1101-1250+"

BAND_ORDER = [
    "1-100", "101-200", "201-300", "301-400", "401-500", "501-600",
    "601-700", "701-800", "801-900", "901-1000", "1001-1100", "1101-1250+"
]

candidates = []
by_band = {b: [] for b in BAND_ORDER}
by_tag = defaultdict(list)

for n in sorted(open_yaml_nums):
    if n in excluded:
        continue
    p = prob_by_num[n]
    f_state = (p.get("formalized") or {}).get("state") or "no"
    oeis_raw = p.get("oeis") or []
    oeis = [x for x in oeis_raw if x and x != "N/A"]
    tags = list(p.get("tags") or [])
    forum = p.get("forum") or {}
    band = band_for(n)
    st = (p.get("status") or {}).get("state") or "open"
    entry = {
        "number": n,
        "url": f"https://www.erdosproblems.com/{n}",
        "status": st,
        "prize": p.get("prize") or "no",
        "tags": tags,
        "formalized": f_state == "yes",
        "formalized_state": f_state,
        "oeis": oeis,
        "forum_posts": forum.get("posts", 0),
        "forum_proof_claims": forum.get("proof_claims", 0),
        "erdosledger_status": ledger_status_map.get(n, "unchecked"),
        "band": band,
    }
    candidates.append(entry)
    by_band[band].append(entry)
    for t in (tags or ["untagged"]):
        by_tag[t].append(entry)

# Compact exclusion reasons per problem (cap repetitive reasons cleanly while keeping all categories)
excluded_json_map = {}
for n in sorted(excluded):
    reasons = excluded[n]
    # Keep up to 15 reasons to keep file compact while preserving all distinct prefixes
    if len(reasons) > 15:
        kept = []
        seen_prefix = set()
        for r in reasons:
            pref = r.split(":")[0]
            if pref not in seen_prefix or len(kept) < 12:
                kept.append(r)
                seen_prefix.add(pref)
        kept.append(f"...(+{len(reasons) - len(kept)} more refs)")
        reasons = kept
    excluded_json_map[str(n)] = reasons

excl_doc = {
    "generated_at": now,
    "sources_checked": {
        "solved_conjectures_main_sha": main_sha,
        "solved_conjectures_research_sha": research_sha,
        "erdosproblems_sha": ep_sha,
        "github_issues_and_prs_count": issue_count,
        "github_pulls_count": len(pulls),
        "peer_dir_readonly": str(PEER_DIR),
        "peer_agent_mail_note": "infra session agy.41bd7d4af470c71e had incomplete local Agent Mail registration; peer active claims extracted read-only from /srv/backup-usb2/work/neon-erdos-2412 (method.py, acquire.sh, sources/)",
    },
    "summary": {
        "total_problems_in_yaml": len(valid_nums),
        "open_in_yaml_count": len(open_yaml_nums),
        "total_excluded": len(excluded),
        "open_yaml_excluded_by_repo_or_peer": len(open_yaml_nums & set(excluded.keys())),
        "open_candidates_remaining": len(candidates),
        "counts_by_category": {k: len(v) for k, v in sorted(cat_sets.items())},
    },
    "peer_claims": {
        "agy.d16ab83a0a266c13": sorted(peer_nums),
    },
    "by_category": {k: sorted(v) for k, v in sorted(cat_sets.items())},
    "excluded_numbers": sorted(excluded.keys()),
    "excluded": excluded_json_map,
}

by_status = defaultdict(list)
for c in candidates:
    by_status[c["status"]].append(c)

open_doc = {
    "generated_at": now,
    "erdosproblems_sha": ep_sha,
    "solved_conjectures_main_sha": main_sha,
    "solved_conjectures_research_sha": research_sha,
    "count": len(candidates),
    "status_counts": {s: len(v) for s, v in sorted(by_status.items())},
    "erdosledger_status_counts": {
        s: sum(1 for c in candidates if c["erdosledger_status"] == s)
        for s in sorted({c["erdosledger_status"] for c in candidates})
    },
    "finitary_open": {
        s: [c["number"] for c in by_status.get(s, [])]
        for s in ("falsifiable", "verifiable", "decidable")
    },
    "band_counts": {b: len(by_band[b]) for b in BAND_ORDER},
    "tag_counts": {t: len(v) for t, v in sorted(by_tag.items(), key=lambda kv: (-len(kv[1]), kv[0]))},
    "candidates": candidates,
    "by_band": by_band,
    "by_tag": dict(sorted(by_tag.items())),
}

def atomic_write_json(path: Path, obj):
    tmp = path.with_suffix(f".json.tmp.{os.getpid()}")
    with tmp.open("w", encoding="utf-8") as f:
        json.dump(obj, f, indent=2)
        f.write("\n")
    os.replace(tmp, path)

atomic_write_json(BASE / "exclusions.json", excl_doc)
atomic_write_json(BASE / "open_candidates.json", open_doc)

print(json.dumps(excl_doc["summary"], indent=2))
print("Peer claims:", sorted(peer_nums))
print("Band counts:", open_doc["band_counts"])
print("Top 15 tags:", list(open_doc["tag_counts"].items())[:15])
