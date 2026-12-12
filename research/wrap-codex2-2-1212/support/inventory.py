import json, pathlib, re, collections, datetime
from pathlib import Path
import subprocess
all_open=sum(json.load(open('open.json')),[])
issues={x["number"]:json.loads(Path('issues/%d.json'%x['number']).read_text()) for x in all_open}
full={n:(' '.join([str(t["title"]),str(t["body"])]+[str(c["body"]) for c in t['discussion']])) for n,t in issues.items()}
print('open:',len(issues),'PRs',sum('pr' in t for t in issues.values()),'comments',sum(len(t['discussion']) for t in issues.values()))
print('comment differences',[(n,len(t["discussion"]),t["comments"]) for n,t in issues.items() if len(t["discussion"])!=t["comments"]])
with open('prscreen','w') as f:
 for n,t in issues.items():
  if 'pr' in t:
   p=t["pr"]
   print(n,p["head"]["sha"][:8],p["base"]["ref"],p['mergeable_state'],'draft' if p['draft'] else '',[r['state'] for r in t['reviews']],len(t['files']),t['files'][0]['filename'] if t['files'] else '',file=f)
with open('match','w') as f,open('active','w') as a,open('early','w') as b:
 for n,t in issues.items():
  if 'pr' in t:continue
  d=[t]+t['discussion']
  patt=r'(?i)(?:\b(?:solved|resolved|disproved|refuted|establishes the conjecture|published on main|proves? the conjecture)\b|(?:complete|full|checked|reviewed|verified|final|explicit) (?:new )?(?:proof|resolution|counterexample|solution|disproof)|ready (?:to publish|for (?:publication|promotion))|prior resolution)'
  hit=[(c['created_at'],m.group(0),str(c['body'])[max(0,m.start()-44):m.end()+58].replace('\n',' ')) for c in d for m in re.finditer(patt,str(c['body']).replace('solved-conjectures',''))]
  y=t["title"].replace('\n',' ')
  if hit:print(n,y[:47],hit[-1][0][:10],hit[-1][2],file=f)
  if t["updated_at"]>'2026-12-10':print(n,y[:80],d[-1]['created_at'],d[-1]['body'][:120].replace('\n',' '),file=a)
  if re.search(r'(?i)(?:erd[oő]s.{0,12}\b(?:417|486|254)\b|totient|preimage of v|logarithmic density|residue classes)',full[n]): print(n,y[:100],file=b)
print('done')
