from pathlib import Path
import json,subprocess,sys
d=Path(sys.argv[1]);x=json.load(open(d/'inputs.json'))
repositories=['1337isnot1337/solved-conjectures','google-deepmind/formal-conjectures','lefttosolve2/open-math-agents','the-omega-institute/trureturing','TheJustinSunPrize/awards','graph-theory-AI/Graph-Theory-LLM-Proofs','graph-theory-AI/graph-conjectures','10m-u/open-problems-catalog','suvrit/count-ex-machina']
term=' '.join('repo:'+i for i in repositories)
n=str(x['problem'])
a=['"Erdos '+n+'"','"Erdos'+n+'"','"Erdős '+n+'"',x['terms'][2],x['terms'][3]]
s={}
for i,k in enumerate(a):
 s['i'+str(i)]=("ISSUE", k+' '+term, "title url ... on Issue{body} ... on PullRequest{body}")
for i,k in enumerate(["erdos"+n,"Erdos "+n,x['terms'][2]]):
 s['r'+str(i)]=("REPOSITORY",k,"nameWithOwner description url")
qs=[]
for key,(typ,pat,_) in s.items():
 z='... on Issue { title url body } ... on PullRequest { title url body }' if typ=='ISSUE' else '... on Repository { nameWithOwner url description }'
 qs.append(key+': search(type:'+typ+',query:'+json.dumps(pat)+',first:60) { '+('issueCount'if typ=='ISSUE'else 'repositoryCount')+' nodes{'+z+'}}')
for n in range(5):
 r=subprocess.run(['gh','api','graphql','-f','query=query{'+''.join(qs)+'}'],capture_output=True,text=True)
 try:
  o=json.loads(r.stdout)
  if not o.get('data'):raise ValueError(str(o)[:175])
  break
 except Exception as e:print(str(e)[:144],r.stderr[:124])
(d/'ghsearch').write_text(json.dumps(o))
if o.get('errors'):print(str(o['errors'])[:290])
for t,v in o['data'].items():
 print(t,v.get('issueCount',v.get('repositoryCount')),[(j['url'].split('/')[-1], j.get('title',j.get('nameWithOwner',''))[:54])for j in v['nodes']][:6])
