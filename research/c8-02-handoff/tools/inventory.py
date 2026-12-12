import json,subprocess,os,datetime,sys,time
def query(fields):
 q='query {repository(owner:"1337isnot1337",name:"solved-conjectures"){'+fields+'} rateLimit{cost remaining}}'
 for k in range(4):
  r=subprocess.run(['gh','api','graphql','-f','query='+q],capture_output=True,text=True)
  if r.returncode==0 and (rep:=json.loads(r.stdout)).get('data',{}).get('repository'): return rep['data']['repository']
  print('api',k,r.stderr[:100],flush=True)
  time.sleep(4+k*4)
 raise RuntimeError(r.stdout[:250])
C='comments(last:12){nodes{databaseId createdAt updatedAt body} pageInfo{hasPreviousPage startCursor}}'
def fetch(kind,fields,n=35):
 fn=kind+'.json'
 cursor=''
 pages=[]
 while True:
  a=query(kind+'(first:'+str(n)+cursor+',states:OPEN,orderBy:{field:CREATED_AT,direction:ASC}){nodes{number title updatedAt '+fields+'} pageInfo{hasNextPage endCursor} totalCount}')[kind]
  pages.extend(a['nodes'])
  print(kind,len(pages),a['totalCount'],flush=True)
  json.dump(pages,open(fn+'.new','w'))
  if not a['pageInfo']['hasNextPage']: break
  cursor=',after:"'+a['pageInfo']['endCursor']+'"'
 os.replace(fn+'.new',fn)
 return pages
if __name__=='__main__':
 if 'targets' in sys.argv:
  print(json.dumps(query(' '.join(f'i{i}:issue(number:{i}){{number title '+C+'}' for i in (808,842,852,836,780,883,240,47,803))),ensure_ascii=False))
 else:
  ps=fetch("pullRequests",'baseRefName headRefName headRefOid mergeable mergeStateStatus reviewDecision isDraft commits(last:1){nodes{commit{statusCheckRollup{state contexts(first:20){nodes{... on CheckRun{name status conclusion}}}}}}} '+C,30)
  ii=fetch("issues",C,45)
  d={x["number"]:x for x in ps+ii}
  todo=[i for i in d if d[i]["comments"]["pageInfo"]["hasPreviousPage"]]
  while todo:
   zz=todo[:7]
   qs=" ".join(f'i{i}:issueOrPullRequest(number:{i}){{... on '+('PullRequest' if 'headRefOid' in d[i] else 'Issue')+'{comments(last:100,before:"'+d[i]['comments']['pageInfo']['startCursor']+'"){nodes{databaseId createdAt updatedAt body} pageInfo{hasPreviousPage startCursor}}}}' for i in zz)
   rs=query(qs)
   for i in zz:
    c=rs['i'+str(i)]['comments']
    c['nodes']+=d[i]['comments']['nodes']
    d[i]['comments']=c
    if not c['pageInfo']['hasPreviousPage']: todo.remove(i)
   print('Long threads remaining',len(todo),flush=True)
  json.dump(d,open('inventory.json.tmp','w'))
  os.replace('inventory.json.tmp','inventory.json')
