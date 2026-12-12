import requests,concurrent.futures,os,json,pathlib,time,sys
from urllib.parse import quote
P=pathlib.Path('.')
def call(pair):
 k,u=pair
 try:
  r=requests.get(u,timeout=50,headers={'User-Agent':'research-scope-check/1.0 (public mathematical scholarship)'})
  if r.ok and len(r.content)>0:(P/k).write_bytes(r.content)
  print(k,r.status_code,len(r.content),flush=True)
 except Exception as e:print(k,str(e)[:120])
q={"problem":"https://www.erdosproblems.com/568","forum":"https://www.erdosproblems.com/forum/thread/568","claims":"https://www.erdosproblems.com/forum/thread/568/proof-claims","inverse":"https://aixiv.online/problems/erdos-568","forum2":"https://lefttosolve.com/p/Erdos568.erdos_568","daily":"https://www.erdosproblemaday.com/report/568","formal":"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/568.lean","ulam.pdf":"https://www.ulam.ai/research/erdos568.pdf", "oeis":"https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/SizeRamseyLinearTree.html","ds.pdf":"https://arxiv.org/pdf/2612.02430", "ds2.pdf":"https://arxiv.org/pdf/2612.02430v1","dem":"https://zenodo.org/api/records/25081176","opn":"https://openproofnetwork.org/problems/erdos-568/", "oc":"https://api.opencitations.net/index/v2/citations/doi:10.1017/S096354830000078X"}
for i,ref in enumerate(["arXiv:2612.02430","DOI:10.1017/S096354830000078X","arXiv:2202.10388","arXiv:2409.05931","DOI:10.1137/22M1481713"]):
 q['ss'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/'+ref+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 q['oa'+str(i)]='https://api.openalex.org/works/https://doi.org/'+(ref[4:] if ref.startswith('DOI:') else '10.48550/arXiv.'+ref[6:])
for i,term in enumerate(['"Erdos 568"','"Erdős" AND "568" AND "Ramsey"','"Ramsey size-linear"','"Ramsey" AND "clique"','"Ramsey" AND "size linear"','"Hng" AND "Lamaison" AND "Ramsey"','"Erdős" AND "size linear"']):
 q['dc'+str(i)]='https://api.datacite.org/dois?query='+quote(term)+'&page%5Bsize%5D=100'
for i,term in enumerate(['568','Ramsey size-linear','clique','size linears']):
 q['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+quote(term)
 q['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+quote(term)+'&per_page=100'
with concurrent.futures.ThreadPoolExecutor(4) as e:list(e.map(call,q.items()))
from bs4 import BeautifulSoup
for name in ['problem','forum','claims','inverse','forum2','daily','oeis','opn']:
 if P.joinpath(name).exists():open(name+'.txt','w').write(BeautifulSoup(open(name,"rb").read(),'html.parser').get_text(' ',strip=True))
for i in range(5):
 if P.joinpath('oa'+str(i)).exists():
  m=json.load(open('oa'+str(i)))
  call(('citing'+str(i),'https://api.openalex.org/works?filter=cites:'+m['id'].split('/')[-1]+'&per_page=200'))
import pymupdf
for nm in P.glob('*.pdf'):
 try:
  d=pymupdf.open(nm)
  open(nm.stem+'.txt','w').write('\n'.join(p.get_text() for p in d))
 except Exception as e:print(nm,e)
