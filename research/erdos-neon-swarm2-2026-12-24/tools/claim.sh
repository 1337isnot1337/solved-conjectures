#!/usr/bin/env bash
set -euo pipefail

BASE="/srv/backup-usb2/work/neon-erdos-swarm2"
CLAIMS_FILE="$BASE/claims/claims.json"
LOCK_FILE="$BASE/claims/.claims.lock"
EXCLUSIONS_FILE="$BASE/exclusions.json"

mkdir -p "$BASE/claims"

exec 9>"$LOCK_FILE"
flock 9

exec python3 - "$CLAIMS_FILE" "$EXCLUSIONS_FILE" "$@" <<'PY'
import json, os, sys
from datetime import datetime, timezone

claims_path = sys.argv[1]
exclusions_path = sys.argv[2]
args = sys.argv[3:]

ALLOWED_STATUSES = {
    "active", "parked", "solved", "verified", "published",
    "rejected", "prior_art", "dropped", "released"
}
BLOCKING_STATUSES = {"active", "solved", "verified", "published"}
STATUS_ALIASES = {"prior-art": "prior_art", "release": "released"}

def now_utc():
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

def load_claims():
    if not os.path.exists(claims_path):
        return {"schema_version": 1, "claims": {}}
    with open(claims_path, "r", encoding="utf-8") as f:
        data = json.load(f)
    if "claims" not in data or not isinstance(data["claims"], dict):
        data = {"schema_version": 1, "claims": {}}
    return data

def save_claims(data):
    tmp = f"{claims_path}.tmp.{os.getpid()}"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=2, sort_keys=True)
        f.write("\n")
    os.replace(tmp, claims_path)

def load_exclusions():
    if not os.path.exists(exclusions_path):
        return {}
    with open(exclusions_path, "r", encoding="utf-8") as f:
        d = json.load(f)
    return d.get("excluded", {})

def usage():
    print(
        "Usage:\n"
        "  claim.sh <problem_num> <worker_name> [status]\n"
        "  claim.sh --check <problem_num>\n"
        "  claim.sh --list\n"
        f"Allowed statuses: {', '.join(sorted(ALLOWED_STATUSES))} (default: active)",
        file=sys.stderr,
    )
    sys.exit(2)

if not args or args[0] in ("-h", "--help"):
    usage()

if args[0] in ("--list", "list"):
    data = load_claims()
    claims = data["claims"]
    if not claims:
        print("(no claims)")
    else:
        for k in sorted(claims, key=lambda x: int(x) if x.isdigit() else 999999):
            c = claims[k]
            print(f"#{k:>4}  status={c.get('status'):<10}  owner={c.get('owner'):<14}  updated={c.get('updated_at')}")
    sys.exit(0)

if args[0] in ("--check", "check"):
    if len(args) != 2:
        usage()
    raw_num = args[1].lstrip("#")
    if not raw_num.isdigit() or int(raw_num) <= 0:
        print(f"ERROR: invalid problem_num: {args[1]!r}", file=sys.stderr)
        sys.exit(2)
    num_str = str(int(raw_num))
    excl = load_exclusions()
    claims = load_claims()["claims"]
    out = {
        "problem": int(num_str),
        "excluded": num_str in excl,
        "exclusion_reasons": excl.get(num_str, []),
        "claim": claims.get(num_str),
    }
    print(json.dumps(out, indent=2))
    sys.exit(0)

if len(args) < 2 or len(args) > 3:
    usage()

raw_num = args[0].lstrip("#")
if not raw_num.isdigit() or int(raw_num) <= 0:
    print(f"ERROR: invalid problem_num: {args[0]!r}", file=sys.stderr)
    sys.exit(2)
num_str = str(int(raw_num))

worker = args[1].strip()
if not worker or any(ch.isspace() for ch in worker):
    print(f"ERROR: invalid worker_name: {args[1]!r}", file=sys.stderr)
    sys.exit(2)

status = args[2].strip().lower() if len(args) == 3 else "active"
status = STATUS_ALIASES.get(status, status)
if status not in ALLOWED_STATUSES:
    print(f"ERROR: invalid status {status!r}. Allowed: {', '.join(sorted(ALLOWED_STATUSES))}", file=sys.stderr)
    sys.exit(2)

data = load_claims()
claims = data["claims"]
existing = claims.get(num_str)
ts = now_utc()

if status == "active":
    excl = load_exclusions()
    if num_str in excl:
        print(
            f"EXCLUDED: Erdős #{num_str} is in exclusions.json: {json.dumps(excl[num_str])}",
            file=sys.stderr,
        )
        sys.exit(3)
    if existing and existing.get("status") == "prior_art":
        print(
            f"EXCLUDED: Erdős #{num_str} was already marked prior_art by {existing.get('owner')}",
            file=sys.stderr,
        )
        sys.exit(3)
    if existing and existing.get("owner") != worker and existing.get("status") in BLOCKING_STATUSES:
        print(
            f"COLLISION: Erdős #{num_str} is already claimed by {existing.get('owner')} "
            f"(status={existing.get('status')}, updated={existing.get('updated_at')})",
            file=sys.stderr,
        )
        sys.exit(1)
else:
    if existing and existing.get("owner") != worker and existing.get("status") in BLOCKING_STATUSES and status != "prior_art":
        print(
            f"COLLISION: cannot set status={status} on Erdős #{num_str}; owned by {existing.get('owner')} "
            f"(status={existing.get('status')})",
            file=sys.stderr,
        )
        sys.exit(1)

if existing is None:
    entry = {
        "problem": int(num_str),
        "owner": worker,
        "status": status,
        "claimed_at": ts,
        "updated_at": ts,
        "history": [{"ts": ts, "worker": worker, "status": status}],
    }
else:
    entry = dict(existing)
    if status == "active":
        entry["owner"] = worker
        if existing.get("owner") != worker:
            entry["claimed_at"] = ts
    elif status == "prior_art":
        entry["owner"] = existing.get("owner") or worker
    entry["status"] = status
    entry["updated_at"] = ts
    hist = list(entry.get("history") or [])
    hist.append({"ts": ts, "worker": worker, "status": status})
    entry["history"] = hist

claims[num_str] = entry
save_claims(data)
print(f"OK: Erdős #{num_str} -> owner={entry['owner']} status={entry['status']} at {ts}")
PY
