import re,json,subprocess as sp,sys,os
from pathlib import Path
w=Path(os.environ['W'])
n=w/sys.argv[1];p=w/sys.argv[2]
def read(path,key):
 return {i['number']:i for i in json.loads((path/(key+'.json')).read_bytes())}
a,b=read(w,"open"),read(p,"open")
pr=read(w,"prs");pr0=read(p,"prs")
c=json.loads((w/"comments.json").read_bytes())
num=sorted(b.keys()-a.keys())
print('gone',num)
gone={"data":{"repository":{}}}
for j in range(0,len(num),35):
 q='{repository(owner:"1337isnot1337",name:"solved-conjectures"){'+' '.join('i%d:issueOrPullRequest(number:%d){ ...on Issue{number title state stateReason url} ...on PullRequest{number title state mergeCommit{oid} url}}'%(i,i)for i in num[j:j+35])+'}}'
 rec=sp.check_output(['gh','api','graphql','-f','query='+q])
 chunk=json.loads(rec)['data']['repository']
 gone['data']['repository'].update(chunk)
 (n/'gone.json').write_text(json.dumps(gone))
 for r in chunk.values():print(r['number'],r['state'],r.get('stateReason') or (r.get('mergeCommit')or {}).get('oid','')[:10],r['title'][:83])
for s in ('prs','open'):
 with (n/(s+'-delta')).open('w') as f:
  d=pr if s=='prs'else {i:x for i,x in a.items() if not x.get('pull_request')}
  for i,x in d.items():
   if i in b and (s=='open' or i in pr0 and x['head']['sha']==pr0[i]['head']['sha']):continue
   print(i,('+'if i not in b else 'u'),(x.get('base')or {}).get('ref',''),x['title'],file=f)
with (n/'ilinks').open('w')as f:
 for i,v in a.items():
  if 'pull_request' in v:continue
  cm=c.get(str(i),[])
  dc=[s for s in cm if s.get('createdAt','')>'2026-12-12T14:26:00Z']
  if not dc and i in b:continue
  msgs='\n'.join(t['body'] for t in dc)
  last=(dc[-1]['body'] if dc else v.get('body')or'').strip().replace('\n',' ')
  tags=sorted(set(map(int,re.findall(r'(?:/pull/|#)(\d+)',msgs)))&pr.keys())
  matches=re.findall(r'(?:fully|solved|full |complet|withdra|resol|proved|publication|prior|merged|closed|releas|hold|claim|partial)',msgs,re.I)
  print(i,v['title'][:48],','.join(map(str,tags)),','.join(sorted({s.lower() for s in matches})),last[:135],sep='\t',file=f)
print('saved')
