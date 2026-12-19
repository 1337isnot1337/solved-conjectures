import json,subprocess as sp,os,time,re,collections,datetime,sys
from pathlib import Path
w=Path(os.environ['W']); repo=os.environ['R']
def run(*args,b=False):
 return sp.check_output(args,text=not b)
def read(name):return json.loads((w/(name+'.json')).read_text())
def save(name,data):(w/(name+'.json')).write_text(json.dumps(data,ensure_ascii=False))
a=read('open');prs=read('prs');c=read('comments')
if sys.argv[1:] and sys.argv[1]=='refresh':
 sp.run(['bash',str(w/'inventory.sh')],check=True)
 a=read('open');prs=read('prs')
def query(q):return json.loads(run('gh','api','graphql','-f','query={repository(owner:"1337isnot1337",name:"solved-conjectures"){'+q+'}}'))['data']['repository']
allp={}
for j in range(0,len(prs),33):
 q=' '.join('p%d:pullRequest(number:%d){number state isDraft baseRefName headRefOid mergeStateStatus reviewDecision mergedAt commits(last:1){nodes{commit{statusCheckRollup{state}}}}}'%(i['number'],i['number']) for i in prs[j:j+33])
 try: allp.update({str(x['number']):x for x in query(q).values() if x})
 except Exception as e:print(str(e)[:200])
save('prstats',allp)
print('PR stats',len(allp),collections.Counter((v['baseRefName'],v['mergeStateStatus'])for v in allp.values()))
print('clean',[(k,v['reviewDecision'],v['commits']['nodes'][0]['commit']['statusCheckRollup']) for k,v in allp.items() if v['mergeStateStatus']=='CLEAN'])
for i in a:
 n=str(i['number'])
 if i['comments']>len(c.get(n,[])) or (n not in c):
  try:
   c[n]=[dict(url=x['html_url'],createdAt=x['created_at'],body=x['body']) for x in json.loads(run('gh','api','--paginate','repos/'+repo+'/issues/'+n+'/comments?per_page=100','--jq','[.[] | {html_url,created_at,body}]').replace(']\n[',','))]
  except Exception as e:print('comment gap',n)
save('comments',c)
print('comments',sum(i['comments'] for i in a),sum(len(c.get(str(i['number']),[]))for i in a),sum(i['comments']>len(c.get(str(i['number']),[])) for i in a))
print('missing PRs check')
missing=set()
def known(shas):
 p=sp.run(['git','cat-file','--batch-check=%(objecttype)'],input=('\n'.join(shas)+'\n'),capture_output=True,text=True)
 return {x for x,y in zip(shas,p.stdout.splitlines()) if y=='commit'}
have=known([p['head']['sha'] for p in prs])
for pr in prs:
 if pr['head']['sha'] not in have:missing.add(pr['number'])
print('missing',len(missing))
if missing:sp.run(['git','fetch','--quiet','--no-tags','origin','main','research']+['refs/pull/%d/head:refs/astra/review/%d'%(i,i) for i in missing],timeout=180)
print('have',len(known([p['head']['sha'] for p in prs])))
