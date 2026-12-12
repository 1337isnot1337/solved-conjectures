import sys,os,subprocess as s,time,json,datetime,re
from pathlib import Path
d=Path(os.environ['d'])
repo=os.environ['repo']
previous=Path(sys.argv[1])
target=Path(sys.argv[2])
since=sys.argv[3]
target.mkdir(exist_ok=True)
def save(name,data):
 (target/name).write_text(json.dumps(data,ensure_ascii=False,separators=(',',':')))
def gh(*args):
 import hashlib
 cache=target/'api'
 cache.mkdir(exist_ok=True)
 key=cache/hashlib.sha256(repr(args).encode()).hexdigest()
 if key.is_file():return key.read_text()
 for i in range(9):
  try:
   p=s.run(['gh','api',*args],capture_output=True,text=True,timeout=540)
  except s.TimeoutExpired:
   print('timeout',args[0][:60],flush=True)
   continue
  if p.returncode==0:
   key.write_text(p.stdout)
   return p.stdout
  print(p.stderr[:180],p.stdout[:160],flush=True)
  if 'rate limit' in p.stderr.lower() or 'rate limit' in p.stdout.lower(): raise RuntimeError('limit')
  time.sleep(2+i)
 raise RuntimeError(args[:2])
def pages(where):
 objs=[]
 i=1
 while True:
  arg='repos/'+repo+'/'+where+'&page='+str(i)
  chunk=json.loads(gh(arg))
  assert isinstance(chunk,list)
  objs.append(chunk)
  if len(chunk)<100:break
  i+=1
 return objs
def now(): return datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')
st=target/'begin'
if not st.is_file():st.write_text(now())
time0=st.read_text()
print('Reading at',time0,flush=True)
def load_prev():
 for f in (previous/'issues').glob('*.json'):
  v=json.loads(f.read_text())
  yield v["number"],v
old=dict(load_prev())
op=pages('issues?state=open&sort=created&direction=asc&per_page=100')
save('open.json',op)
issues={t['number']:t for a in op for t in a}
print('open', len(issues),'pages',list(map(len,op)), 'PRs',sum('pull_request' in t for t in issues.values()),flush=True)
diff=pages('issues/comments?sort=updated&direction=asc&per_page=100&since='+since)
save('updates.json',diff)
print("comments since",since,list(map(len,diff)),flush=True)
allcomm={n:{c['id']:c for c in old.get(n,{}).get('discussion',[])} for n in issues}
for batch in diff:
 for c in batch:
  n=int(c['issue_url'].split('/')[-1])
  if n in issues:allcomm[n][c['id']]=c
def flatten(ls): return sum(ls,[])
for n,t in issues.items():
 v=allcomm[n]
 if len(v)!=t["comments"] and (len(v)<t["comments"] or sum(c['created_at']<=time0 for c in v.values())>t['comments']):
  print('refresh',n,len(v),t["comments"],flush=True)
  t['discussion']=flatten(pages(f'issues/{n}/comments?per_page=100'))
 else: t["discussion"]=sorted(v.values(),key=lambda c:c["id"])
print('comments',sum(len(t["discussion"]) for t in issues.values()),flush=True)
prs=[t for t in issues.values() if 'pull_request' in t]
pquery="""query($ids:[ID!]!){nodes(ids:$ids){... on PullRequest{number state headRefName headRefOid baseRefName baseRefOid isDraft reviewDecision mergeStateStatus mergeable files(first:65){totalCount nodes{path}} reviews(first:30){totalCount nodes{state body}} reviewThreads(first:25){totalCount nodes{isResolved comments(first:5){nodes{body}}}} commits(last:1){nodes{commit{statusCheckRollup{state contexts(first:25){nodes{... on CheckRun{name status conclusion detailsUrl} ... on StatusContext{context state targetUrl}}}}}}}}}}"""
prdata={}
for offset in range(0,len(prs),25):
 a=prs[offset:offset+25]
 p=json.loads(gh('graphql','-f','query='+pquery,*[y for t in a for y in ('-f','ids[]='+t["node_id"])]))
 assert 'errors' not in p,str(p)[:220]
 for q in p['data']['nodes']:
  prdata[q['number']]=q
  j=issues[q['number']]
  j['pr']=dict(head=dict(sha=q['headRefOid'],ref=q['headRefName']),base=dict(ref=q['baseRefName'],sha=q['baseRefOid']),draft=q['isDraft'],mergeable_state=q['mergeStateStatus'])
  j['reviews']=q['reviews']['nodes']
  j['files']=[dict(filename=f['path']) for f in q['files']['nodes']]
  if q['files']['totalCount']>len(j['files']):
   previous_file=old.get(q['number'],{})
   if previous_file.get('pr',{}).get('head',{}).get('sha')==q['headRefOid'] and len(previous_file.get('files',[]))==q['files']['totalCount'] and all(x['filename']==y['filename'] for x,y in zip(previous_file.get('files',[]),j['files'])):
    j['files']=previous_file['files']
   else:j['files']=flatten(pages(f'pulls/{q["number"]}/files?per_page=100'))
  if q['reviews']['totalCount']>len(j['reviews']):j['reviews']=flatten(pages(f'pulls/{q["number"]}/reviews?per_page=100'))
  if q['reviewThreads']['totalCount']>0:j['review_comments']=flatten(pages(f'pulls/{q["number"]}/comments?per_page=100'))
print("PR data",len(prdata),flush=True)
save("checks.json",prdata)
(target/'issues').mkdir(exist_ok=True)
for n,t in issues.items():save(f'issues/{n}.json',t)
(target/'time').write_text(time0+'\n'+now()+'\n')
print('no longer open',sorted(set(old)-set(issues)),flush=True)
print("complete",now(),flush=True)
