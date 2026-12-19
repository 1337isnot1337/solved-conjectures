import json,requests,os,sys,subprocess,re,time
from urllib.parse import quote as q
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
d=Path(sys.argv[1]);d.mkdir(exist_ok=True)
ul=sys.argv[2]
terms=sys.argv[3:];urls={}
for k,term in enumerate(terms):
 for s,base,end in [('dc','https://api.datacite.org/dois?query=','&page%5Bsize%5D=50'),('hex','https://hexagonmath.org/api/v1/works?q=','&per_page=100'),('pal','https://data.palomar-registry.org/api/v1/results?q=','')]:
  urls[s+str(k)]=base+q(term)+end
urls['val']='https://api.datacite.org/dois?query=prefix:10.83295%20AND%20'+q(terms[0])+'&page%5Bsize%5D=50'
urls.update({'openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','mathdis':'https://mathdiscoveries.org/','erdosday':'https://erdosproblemaday.com/','omega':'https://trureturing.org/','aixiv':'https://aixiv.online/problems/erdos-'+ul,'arxiv':'https://export.arxiv.org/api/query?search_query=all:'+q('"'+terms[0]+'"')+'&sortBy=submittedDate&sortOrder=descending&max_results=90','erdos':'https://www.erdosproblems.com/'+ul,'forum':'https://www.erdosproblems.com/forum/thread/'+ul,'ulam.pdf':'https://www.ulam.ai/research/erdos'+ul+'.pdf','formal':'https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/'+ul+'.lean','erdos-papers':'https://www.renyi.hu/~p_erdos/','omega-solutions':'https://trureturing.org/research','ss':'https://api.semanticscholar.org/graph/v1/paper/search?query='+q(terms[-1])+'&fields=title,year,externalIds,abstract&limit=15','oa':'https://api.openalex.org/works?search='+q(terms[-1])+'&per_page=10','crossref':'https://api.crossref.org/works?query.title='+q(terms[-1])+'&rows=4'})
for repo in ['graph-theory-AI/graph-conjectures','graph-theory-AI/Graph-Theory-LLM-Proofs','10m-u/open-problems-catalog','suvrit/count-ex-machina','lefttosolve2/open-math-agents','TheJustinSunPrize/awards','the-omega-institute/trureturing','mnn31/erdos-lean','WanfangChen/Erdos','rjwalters/lean-genius','leanprover-community/mathlib4']:
 urls[repo.split('/')[1]]='https://raw.githubusercontent.com/'+repo+'/HEAD/README.md'
(d/'urls.json').write_text(json.dumps(urls,indent=1))
def fetch(x):
 k,url=x
 try:
  r=requests.get(url,timeout=18)
  (d/k).write_bytes(r.content)
  print(k,r.status_code,len(r.content),flush=True)
 except Exception as e:print(k,str(e)[:160],flush=True)
with ThreadPoolExecutor(6) as p:list(p.map(fetch,urls.items()))
