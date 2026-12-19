from pathlib import Path as P
import os,json,re,subprocess,sys
d=P(os.environ['d']);s=d/('run'+sys.argv[1])
prev={x['n']:x for x in map(json.loads,(s/'prevopen').read_text().splitlines())}
rows={}
for n in map(int,(s/'closed').read_text().splitlines()):
 if n in prev:rows[n]=prev[n]
for tag in ['issue','pr']:
 nums=[n for n,v in rows.items() if v['pr']==(tag=='pr')]
 for j in range(0,len(nums),28):
  block=nums[j:j+28]
  fields='state stateReason closedAt' if tag=='issue' else 'state closedAt mergedAt mergeCommit{oid}'
  q='{repository(owner:"1337isnot1337",name:"solved-conjectures"){'+ ' '.join(f'q{n}:'+('issue' if tag=='issue' else 'pullRequest')+f'(number:{n})'+'{'+fields+' comments(last:1){nodes{body}}}' for n in block)+'}}'
  for _ in range(6):
   x=subprocess.run(['gh','api','graphql','-f','query='+q],text=True,capture_output=True)
   if not x.returncode:break
  if x.returncode:print('failed',tag,j,x.stderr[:120]);continue
  for i,z in json.loads(x.stdout)['data']['repository'].items():
   v=rows[int(i[1:])];v['receipt']=z
  (s/'closures.json').write_text(json.dumps(rows,ensure_ascii=False))
from collections import Counter
print(Counter((v['pr'],v.get('receipt',{}).get('state','?'),v.get('receipt',{}).get('stateReason')) for v in rows.values()))
for kind in ['missing','notplanned','merged','unlinked']:
 ids=[n for n,v in rows.items() if (('receipt' not in v) if kind=='missing' else (v.get('receipt',{}).get('stateReason')=='NOT_PLANNED') if kind=='notplanned' else (v.get('receipt',{}).get('state')=='MERGED') if kind=='merged' else (not v['pr'] and v.get('receipt',{}).get('stateReason')=='COMPLETED' and not re.search('publish|main|pull/|commit/|PR |[0-9a-f]{8}',str(v['receipt']['comments']))))]
 print(kind,ids)
