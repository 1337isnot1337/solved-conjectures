import json,sys,os,subprocess,re
from pathlib import Path
a,b=map(Path,sys.argv[1:])
delta=sorted({int(x.stem) for x in (a/'issues').glob('*.json')}-{int(x.stem) for x in (b/'issues').glob('*.json')})
if not delta:
 (b/"closed.json").write_text("{}")
 print("No newly closed entries between open snapshots")
 sys.exit(0)
query='query {repository(owner:"1337isnot1337",name:"solved-conjectures") {'+' '.join('n'+str(n)+':issueOrPullRequest(number:'+str(n)+'){... on Issue {number title state stateReason closedAt comments(last:1){nodes{body}}} ... on PullRequest {number title state mergedAt closedAt baseRefName mergeCommit{oid}}}' for n in delta)+'}}'
for t in range(8):
 p=subprocess.run(['gh','api','graphql','-f','query='+query],capture_output=True,text=True)
 if not p.returncode:break
else:sys.exit(p.stderr[:180])
res=json.loads(p.stdout)['data']['repository']
(b/'closed.json').write_text(json.dumps(res))
for q in res.values():print(q['number'],q['state'],q.get('baseRefName',q.get('stateReason')),q['title'][:50],(q.get('mergeCommit') or {}).get('oid','')[:10],(q['comments']['nodes'][-1]['body'][-190:] if q.get('comments',{}).get('nodes') else '').replace('\n',' '))
