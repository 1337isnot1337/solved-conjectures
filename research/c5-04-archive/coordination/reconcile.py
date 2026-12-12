import json,sys,subprocess as sp,collections,re,pathlib
from pathlib import Path
def load(p):return [json.loads(x) for x in open(p+'.jsonl')]
old=json.load(open('previous-comments.json'))
comments={int(i):{o['id']:o for o in l} for i,l in old.items()}
for o in load('new'):
 i=int(o['issue_url'].split('/')[-1]);comments.setdefault(i,{})[o['id']]=o
for file in Path('.').glob('com_*.jsonl'):
 i=int(file.stem.split('_')[1]);comments[i]={o['id']:o for o in load('com_'+str(i))}
issues={o['number']:o for o in load("open")};closed={o['number']:o for o in load('closed')};prs={o['number']:o for o in load("prs")}
print(len(issues),len(prs),len(closed),sum(o['pr'] and bool(o['merged']) for o in closed.values()))
gaps=[]
for i,o in issues.items():
 if len(comments.get(i,{})) < o['comments']:gaps.append(i)
print("gaps",len(gaps),gaps[:25])
with open('comments.json','w') as f:json.dump({i:sorted(d.values(),key=lambda c:c['id']) for i,d in comments.items()},f)
with open('recent.txt','w') as f:
 for i,o in issues.items():
  if len(comments.get(i,{})):
   r=sorted(comments[i].values(),key=lambda c:c['id'])[-1];print(i,r['created_at'],o['title'][:52],r['body'].replace('\n',' ')[:200],file=f)
for i in map(int,sys.argv[1:]):
 print(i)
 for c in sorted(comments.get(i,{}).values(),key=lambda c:c['id'])[-3:]:print(c['created_at'],c['body'][:415])
open('gaps','w').write(' '.join(map(str,gaps)))
