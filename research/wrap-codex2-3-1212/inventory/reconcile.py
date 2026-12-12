import json,os,sys,subprocess as sp,time,datetime,re,pathlib,collections
P=pathlib.Path;st=P(os.environ['ST']);r=os.environ['R'];d=st/sys.argv[1];d.mkdir(exist_ok=True)
prior=st/sys.argv[2] if len(sys.argv)>2 else None
def run(*args,data=None):
 for i in range(4):
  p=sp.run(args,input=data,capture_output=True,text=True)
  if not p.returncode:return p.stdout
  print('retry',args[:3],p.stderr[:100],flush=True)
 raise Exception(p.stderr[:140])
def put(key,o):
 (d/(key+'.json')).write_text(json.dumps(o))
def get(ep):
 return json.loads(run('gh','api',ep))
def pages(ep):
 res=[]
 for i in range(1,101):
  a=get(ep+'&per_page=100&page='+str(i));res.extend(a)
  if len(a)<100:break
 return res
def now():return datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')
t=now();print('start',t,flush=True);(d/'start').write_text(t)
base='repos/'+r
since=(prior/'start').read_text() if prior else '2026-12-12T06:42:00Z'
if not prior:cs=json.load(open('prior/all-comments.json'))
else:cs=json.load(open(prior/'all-comments.json'))
for n,rows in cs.items():
 for x in rows:
  if 'html_url' not in x:x['html_url']='https://github.com/'+r+'/issues/'+str(n)+'#issuecomment-'+str(x['id'])
idx={int(n):{x['html_url']:x for x in v if "html_url" in x and "created_at" in x and "body" in x} for n,v in cs.items()}
q='''query($after:String){repository(owner:"1337isnot1337",name:"solved-conjectures"){
pullRequests(states:OPEN,first:60,orderBy:{field:CREATED_AT,direction:ASC},after:$after){pageInfo{endCursor hasNextPage} nodes{
number baseRefName headRefName headRefOid mergeStateStatus isDraft reviews(last:15){totalCount nodes{body state url submittedAt}} commits(last:1){nodes{commit{statusCheckRollup{state}}}}}}}}'''
prs={};after=None
while True:
 a=json.loads(run('gh','api','graphql','--input','-',data=json.dumps({'query':q,'variables':{'after':after}})))['data']['repository']['pullRequests'];prs.update({x['number']:x for x in a['nodes']});after=a['pageInfo']['endCursor']
 if not a['pageInfo']['hasNextPage']:break
put('gql',prs);print('prs',len(prs),flush=True)
o=pages(base+'/issues?state=open&sort=created&direction=asc');o={x['number']:x for x in o};put('open',list(o.values())); print('open',len(o),flush=True)
delta=pages(base+'/issues/comments?sort=updated&direction=asc&since='+since)
put('delta',delta)
with open(d/'recent','w') as f:
 for x in delta:
  n=int(x['issue_url'].split('/')[-1]);y={k:x[k] for k in ('html_url','body','updated_at','created_at')};idx.setdefault(n,{})[y['html_url']]=y;print(n,x['updated_at'],' '.join(x['body'].split())[:220],sep='\t',file=f)
print('delta',len(delta),flush=True)
gap=[n for n,x in o.items() if x['comments']!=len(idx.get(n,{}))]
print('gaps',len(gap),gap[:20],flush=True)
if len(gap)>95: raise RuntimeError('Suspicious number of mismatches')
for n in gap:
 z=pages(base+'/issues/'+str(n)+'/comments?sort=created&direction=asc')
 idx[n]={x['html_url']:{k:x[k] for k in ('html_url','body','updated_at','created_at')} for x in z}
put('all-comments',{k:list(v.values()) for k,v in idx.items()});I=[];P1=[]
for n,x in o.items():
 com=sorted(idx.get(n,{}).values(),key=lambda c:c['created_at'])
 v=dict(number=n,title=x['title'],updatedAt=x['updated_at'],body=x['body'] or '',labels={'nodes':[{'name':l['name']} for l in x['labels']]},comments={'totalCount':len(com),'nodes':[{'body':z['body'],'createdAt':z['created_at'],'url':z['html_url']} for z in com]})
 if 'pull_request' not in x:I.append(v);continue
 if n not in prs:
  u=get(base+'/pulls/'+str(n));prs[n]=dict(baseRefName=u['base']['ref'],headRefName=u['head']['ref'],headRefOid=u['head']['sha'],mergeStateStatus=u['mergeable_state'],isDraft=u['draft'],reviews={'nodes':[]})
 v.update(prs[n]);P1.append(v)
put('issues',I);put('pullRequests',P1)
print('inventory',len(I),len(P1),sum(len(x['comments']['nodes']) for x in I+P1),collections.Counter(p['mergeStateStatus'] for p in P1),flush=True)
closed=pages(base+'/issues?state=closed&since='+since+'&sort=updated&direction=asc');put('closed',closed)
print('closed',[(c['number'],c.get('state_reason'),bool(c.get('pull_request',{}).get('merged_at'))) for c in closed if c['closed_at'] and c['closed_at']>=since][:34],flush=True)
run('git','fetch','-q','origin','main','research');run('git','fetch','-q','origin','pull/1695/head:refs/astra/1695-'+sys.argv[1])
refs={b:run('git','rev-parse',b).strip() for b in ['origin/main','origin/research','refs/astra/1695-'+sys.argv[1]]};put('refs',refs);print('refs',refs,flush=True)
for b in ['origin/main','origin/research']:
 (d/(b.split('/')[1]+'.policy')).write_text(run('git','show',refs[b]+':AGENTS.md'))
host='repos/1337isnot1337/1337isnot1337.github.io/actions/runs?per_page=8';put('host',get(host)['workflow_runs'])
for name in ['catalogue-provenance','build-manifest']:
 (d/(name+'.json')).write_text(run('curl','-fsSL','--retry','2','https://itsdavis.com/solved-conjectures/'+name+'.json'))
print(now(),'done',flush=True)
