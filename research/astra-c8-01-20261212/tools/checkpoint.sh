#!/bin/bash
set -euo pipefail
stamp=$1
start=$d/run$stamp
mkdir -p "$start"
date -u
git fetch origin main research --no-tags
git rev-parse origin/main origin/research > "$start/refs"
git diff origin/main origin/research -- AGENTS.md > "$start/policy"
for type in issues pulls;do
 if test "$type" = issues;then name=open;fmt='.[]|{n:.number,t:.title,pr:has("pull_request"),l:[.labels[].name],b:.body,c:.comments,u:.updated_at,created:.created_at}';else name=pulls;fmt='.[]|{n:.number,base:.base.ref,sha:.head.sha,head:.head.ref,draft:.draft,t:.title}';fi
 for i in {1..5};do
  if gh api --paginate "repos/$repo/$type?state=open&per_page=100" --jq "$fmt" > "$start/$name"; then break;fi
  if test "$i" = 5;then exit 1;fi
 done
 cp "$d/$name.jsonl" "$start/prev$name"
 cp "$start/$name" "$d/$name.jsonl"
done
wc -l "$start"/{open,pulls}
export start
python3 - <<'PY'
from pathlib import Path
import json,os
d=Path(os.environ['d']);s=Path(os.environ['start'])
def load(n):return {x['n']:x for x in map(json.loads,(s/n).read_text().splitlines())}
p,a,p0,a0=map(load,['pulls','open','prevpulls','prevopen'])
# Include any PR opened during pagination by using the PR page with a fresh comment query.
for x in p.keys()-a.keys():a[x]={**p[x],"pr":True,"l":[],"b":"","u":"9999"}
if p.keys()-load('open').keys():(d/'open.jsonl').write_text(''.join(json.dumps(x)+'\n' for x in a.values()))
print('Open PR issue mismatch',sorted(n for n in a if a[n]['pr'] and n not in p))
print('Closed',sorted(a0.keys()-a.keys()))
(s/'closed').write_text('\n'.join(str(n) for n in sorted(a0.keys()-a.keys())))
changed=set(x for x in p if p[x]!=p0.get(x) or not (d/f'p{x}.json').exists())
(s/'heads').write_text(''.join('+refs/pull/%s/head:refs/astra8/p%s\n'%(n,n) for n in sorted(changed)))
(s/'fresh').write_text(' '.join(map(str,sorted(changed))))
print('Review material to update',len(changed))
PY
if test -s "$start/heads";then git fetch --no-tags origin --stdin < "$start/heads" > "$start/headdata" 2>&1;fi
python3 "$d/syncnext.py" > "$start/sync"
python3 "$d/recnext.py" > "$start/rec"
if grep -q ' MISSING ' "$d/summary";then
  awk '/ MISSING /{print "+"$3":refs/astra8/r" stamp "-" $1}' stamp="$stamp" "$d/summary" >"$start/missing"
  git fetch --no-tags origin --stdin < "$start/missing" > "$start/remedy" 2>&1
  mv "$start/fresh" "$start/fresh0"
  awk '/ MISSING /{print $1}' "$d/summary" > "$start/fresh"
  python3 "$d/recnext.py" > "$start/rec2"
fi
python3 "$d/extra.py" > "$start/extra"
cat "$start/rec" |head -9
tail -20 "$start/extra"
date -u
