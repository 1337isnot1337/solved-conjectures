import subprocess,json,pathlib,time,sys
d=pathlib.Path(__file__).parent
def query(q):
 for tries in range(8):
  p=subprocess.run(['gh','api','graphql','-f','query=query{repository(owner:"1337isnot1337",name:"solved-conjectures"){'+q+'}}'],capture_output=True,text=True)
  try:return json.loads(p.stdout)['data']['repository']
  except Exception: print(p.stderr[:150],flush=True);time.sleep(2+tries)
 raise ValueError(q[:100])
def getcomments():
 issueids=sorted((x['number'] for x in json.load(open(d/'open.json')) if x['comments']),reverse=True)
 sel=[156,155,842,808,883,780,852,803,967,832,1145,1097,152,296,45,796,1138]
 issueids=[n for n in sel if n in issueids]+[n for n in issueids if n not in sel]
 out={}; cursors={};k=0
 while issueids:
  items=issueids[:28];issueids=issueids[28:]
  q=' '.join('n%d:issueOrPullRequest(number:%d){... on Issue{comments(last:100%s){nodes{createdAt body url}pageInfo{hasPreviousPage startCursor}}}... on PullRequest{comments(last:100%s){nodes{createdAt body url}pageInfo{hasPreviousPage startCursor}}}}'%(n,n,*([(',before:"'+cursors[n]+'"') if n in cursors else '']*2)) for n in items)
  data=query(q)
  for n in items:
   if not data.get('n%d'%n): continue
   com=data['n%d'%n]['comments']
   out[n]=com['nodes']+out.get(n,[])
   if com['pageInfo']['hasPreviousPage']:
    cursors[n]=com['pageInfo']['startCursor'];issueids.append(n)
  k+=1
  (d/'comments.tmp').write_text(json.dumps(out,ensure_ascii=False)); (d/'comments.tmp').replace(d/'comments.json')
  print(k,len(out),len(issueids),sum(map(len,out.values())),flush=True)
def prstate():
 cur='';out=[]
 while True:
  rs=query('pullRequests(states:OPEN,first:50%s){nodes{number title mergeable mergeStateStatus reviewDecision isDraft baseRefName headRefOid commits(last:1){nodes{commit{statusCheckRollup{state}}}}}pageInfo{hasNextPage endCursor}}'%cur)['pullRequests']
  out+=rs['nodes']
  if not rs['pageInfo']['hasNextPage']:break
  cur=',after:"'+rs['pageInfo']['endCursor']+'"'
 (d/'prstate.json').write_text(json.dumps(out,ensure_ascii=False))
 print('PRs',len(out))
if __name__=="__main__":getcomments()
if __name__=="__main__":prstate()
