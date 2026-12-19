from pathlib import Path
import json,re,collections,subprocess as sp,os,sys
d=Path(__file__).parent
manifest=json.load(open(d/'build-manifest.json'))
arr=manifest['results']
readme=sp.check_output(['git','show',manifest['source_commit']+':README.md']).decode()
r=readme.split('## Results\n')[1].split('\n## ')[0]
rank=[re.findall(r'\(results/([^/]+)/\)\s*\|\s*(✅|🟢|🟡|⬜)',l) for l in r.splitlines() if '**' in l and '(results/' in l]
res=[p[k]for k in range(2) for p in rank if k<len(p)]
print('live rank',len(res),'all',len(arr))
print(collections.Counter((i['status'],i['scope']) for i in arr))
print('rank mismatches',[(j,a,z['slug']) for j,((a,b),z) in enumerate(zip(res,arr)) if a!=z['slug']][:5])
print('rank emoji mapping',collections.Counter((b,z['status']) for (a,b),z in zip(res,arr)))
others=readme.split('## Major theorem consequences')[1].split('## Current research')[0]
pub=re.findall(r'\(results/([^/]+)/\)',others)
print('partial and supplements',len(pub),'missing',set(q['slug'] for q in arr[len(res):])-set(pub))
op={z['number']:z for z in json.load(open(d/'open.json'))}
comments=json.load(open(d/'comments.json'))
ap=set()
for row in open(d/'mcases'):
 if not row.startswith('R '):continue
 ids=row.split(' OPEN ')[1].split(' PR')[0]
 for n in ids.split(','):
  if n and int(n) not in [1,156,155,1138]:ap.add(int(n))
with open(d/'scope','w') as h:
 for n in sorted(ap):
  x=op[n]
  a=(comments.get(str(n))or[{'body':x['body']}])[-1]['body']
  plain=re.sub(r'\]\(https?.*?\)',']',a)
  print(n,x['title'][:40],re.sub(r'\s+',' ',plain)[-290:],file=h)
cases=json.load(open(d/'rcover.json'))
with open(d/'reviews','w') as h:
 for k,v in cases.items():
  topic=''.join(v['topics'])[:112]
  conc=[s for p,s in v['conclusions'] if re.search(r'we (?:answer|resolve|disprove|settle)|complete (?:answer|solution|proof|resolution)|remains (?:open|unresolved)|counterexample|earlier resolution|withdraw',s,re.I)]
  if not conc:continue
  print(k,topic.replace('\n',' '),conc[0][:132],file=h)
print(len(ap),'related issues')
