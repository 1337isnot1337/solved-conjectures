from q import *
import subprocess,time,random
def graphql(query):
 for attempt in range(9):
  p=subprocess.run(['gh','api','graphql','-f','query='+query],capture_output=True,text=True)
  if p.returncode==0:return json.loads(p.stdout)['data']['repository']
  print('retry',attempt,p.stderr[:240],flush=True)
  time.sleep(3+attempt)
 raise ValueError('failure')
def getbatch(batch):
 more=[]
 query=[]
 for n,cursor in batch:
  x=a[n]
  target="pullRequest" if x["pr"] else "issue"
  after=f',before:"{cursor}"' if cursor else ''
  extra='mergeable mergeStateStatus reviewDecision headRefOid commits(last:1){nodes{commit{statusCheckRollup{state}}}}' if x['pr'] and not cursor else ""
  query.append(f'q{n}:{target}(number:{n})'+'{state updatedAt '+extra+' comments(last:100'+after+'){pageInfo{hasPreviousPage startCursor} nodes{url createdAt body}}}')
 z=graphql('{repository(owner:"1337isnot1337",name:"solved-conjectures"){'+" ".join(query)+'}}')
 for n,cursor in batch:
  item=z['q'+str(n)]
  if not item:continue
  path=d/f'c{n}.json'
  page=item['comments'].pop('pageInfo')
  if cursor:
   old=json.loads(path.read_text())
   old['comments']['nodes']=item['comments']['nodes']+old['comments']['nodes']
   item=old
  path.write_text(json.dumps(item,ensure_ascii=False))
  if page['hasPreviousPage']:more.append((n,page['startCursor']))
 return more
priority=[156,1695,842,808,852,883,1097,1352,45,56,60,296,1474,1709,298,336,72,870,780,1211,1541,315,809,1693,1691,1707,1708,1711]
idx=[n for n in priority if n in a]+sorted(set(a)-set(priority),key=lambda n:a[n]['u'],reverse=True)
if len(sys.argv)>1:idx=list(map(int,sys.argv[1:]))
batch=[(n,None) for n in idx if a[n]['pr'] or not (d/f'c{n}.json').exists() or len(sys.argv)>1 or json.loads((d/f'c{n}.json').read_text())['updatedAt']<a[n]['u']]
while batch:
 group=batch[:22]
 batch=batch[22:]+getbatch(group)
 print(len(batch),'remaining',flush=True)
