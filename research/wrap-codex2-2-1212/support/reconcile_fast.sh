#!/bin/bash
set -eu
export d="$A" repo="$R" GOMAXPROCS=1
cd "$A"
last=$1
to=$2
[ -s "$last/time" ]
mkdir -p "$to"
date -u
python3 -u recon_fast.py "$last" "$to" "$(head -1 "$last/time")" >> "$to/recon.log" 2>&1 || { tail -20 "$to/recon.log";exit 1; }
tail -10 "$to/recon.log"
git -C tree fetch origin research main --no-tags
(cd "$to"; python3 -u ../inventory.py > inventory.log)
head -c 440 "$to/inventory.log"
python3 -u audit_refs.py "$to" "$(tail -1 "$last/refs")" > "$to/audit.txt"
tail -n 2 "$to/audit.txt"|cut -c1-300
cat "$to/refs"
wc -l "$to"/{barriers,candidates,closure,summaries,unlinked}
date -u
