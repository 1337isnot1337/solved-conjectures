from pathlib import Path
import requests,subprocess,concurrent.futures,json
root=Path('venues271')
root.mkdir(exist_ok=True)
jobs=[]
def add(k,u,**p): jobs.append((k,u,p))
for k,r in [('omega','the-omega-institute/trureturing'),('fc','google-deepmind/formal-conjectures'),('agents','lefttosolve2/open-math-agents'),('sun','TheJustinSunPrize/awards'),('own','1337isnot1337/solved-conjectures')]:
 for t,q in [('word','"Stanley sequence"'),('number','"erdosproblems.com/271"')]:
  add(k+t,'https://api.github.com/search/issues',q='repo:'+r+' '+q+' in:title,body,comments',per_page=100)
for k,q in [('repo1','Stanley sequences'),('repo2','erdos 271')]:
 add(k,'https://api.github.com/search/repositories',q=q,per_page=50)
for i,q in enumerate(['"Stanley sequences"','"Stanley sequence"','"Odlyzko-Stanley"','creators.name:Sothanaphan AND "Stanley"','prefix:10.83295 AND "Stanley"']):
 add('dc'+str(i),'https://api.datacite.org/dois',query=q,**{'page[size]':100})
for k,u in [('hex','https://hexagonmath.org/api/v1/works'),('pal','https://data.palomar-registry.org/api/v1/results')]:
 for i,q in enumerate(['Stanley sequence','Erdős 271']):add(k+str(i),u,q=q,per_page=100)
for k,u in {'oai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','ulam':'https://www.ulam.ai/research/erdos271.pdf','fcstmt':'https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/271.lean','wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','oeis':'https://oeis.org/A005487/internal','oeishist':'https://oeis.org/A005487/history','mathdb':'https://mathdb.com/p/336396/odlyzko-stanley-dichotomy-conjecture-for-stanley-sequence-gr','s2':'https://api.semanticscholar.org/graph/v1/paper/arXiv:1408.4710/citations?fields=title,abstract,externalIds&limit=1000','mathdisc':'https://mathdiscoveries.org/','aixiv':'https://aixiv.online/search?q=Stanley+sequence','ttru':'https://trureturing.org','lee':'https://api.github.com/repos/LeeMarshall1113/ai-math-results/releases?per_page=100','mathlib':'https://api.github.com/repos/leanprover-community/mathlib4/git/trees/HEAD?recursive=1'}.items():add(k,u)
for i,q in enumerate(['Some curious sequences constructed with the greedy algorithm','On the growth of Stanley sequences','Novel structures in Stanley sequences','Irregular Stanley sequences plausibly do not have growth','On a sequence of integers avoiding 3-term arithmetic progressions']):add('oa'+str(i),'https://api.openalex.org/works',filter='title.search:'+q,per_page=8)
for k,r,b in [('principia','PrincipiaMathOrg/math-solutions','HEAD'),('omegaTree','the-omega-institute/trureturing','dev'),('leeTree','LeeMarshall1113/ai-math-results','HEAD'),('graph1','graph-theory-AI/graph-conjectures','HEAD'),('graph2','graph-theory-AI/Graph-Theory-LLM-Proofs','HEAD'),('cat','10m-u/open-problems-catalog','HEAD'),('suv','suvrit/count-ex-machina','HEAD')]:
 add(k,'https://api.github.com/repos/'+r+'/git/trees/'+b,recursive=1)
def job(item):
 k,u,p=item
 try:
  if u.startswith('https://api.github.com/'):
   a=subprocess.run(['gh','api','--method','GET',u[len('https://api.github.com/'):]]+[a for key,value in p.items() for a in ('-f',key+'='+str(value))],capture_output=True,timeout=30)
   content,status=a.stdout,a.returncode
  else:
   a=requests.get(u,params=p,timeout=25);content,status=a.content,a.status_code
  (root/k).write_bytes(content)
  return k,status,len(content)
 except Exception as err:return k,repr(err)
with concurrent.futures.ThreadPoolExecutor(5) as ex:
 for res in ex.map(job,jobs):print(*res,flush=True)
