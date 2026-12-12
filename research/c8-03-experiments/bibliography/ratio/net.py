import requests,concurrent.futures,os,json,pathlib,time,sys
from urllib.parse import quote
P=pathlib.Path('.')
def call(pair):
 k,u=pair
 try:
  r=requests.get(u,timeout=27,headers={'User-Agent':'research-scope-check/1.0 (public mathematical scholarship)'})
  if r.ok and len(r.content)>0:(P/k).write_bytes(r.content)
  print(k,r.status_code,len(r.content),flush=True)
 except Exception as e:print(k,str(e)[:120])
q={"problem":"https://www.erdosproblems.com/1013","forum":"https://www.erdosproblems.com/forum/thread/1013","claims":"https://www.erdosproblems.com/forum/thread/1013/proof-claims","inverse":"https://www.erdosproblems.com/1104","forum2":"https://www.erdosproblems.com/forum/thread/1104","daily":"https://www.erdosproblemaday.com/report/1013","formal":"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/1013.lean","ulam.pdf":"https://www.ulam.ai/research/erdos1013.pdf","oeis":"https://oeis.org/A292528","primary.pdf":"https://users.renyi.hu/~p_erdos/1971-25.pdf","oc":"https://api.opencitations.net/index/v2/citations/doi:10.1137/21M1437573","cr":"https://api.crossref.org/works?rows=15&query.title=minimum+triangle-free+chromatic+order","arxiv":"https://arxiv.org/abs/2510.19718","irreg":"https://zenodo.org/api/records/24863569","aixiv":"https://aixiv.online/search?q=Erdos+1013","openai":"https://raw.githubusercontent.com/openai/math/main/CONTENTS.md","val":"https://api.datacite.org/dois?prefix=10.83295&query=triangle-free&page%5Bsize%5D=100","wikipedia":"https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics","mdisc":"https://mathdiscoveries.org/"}
for i,ref in enumerate(["arXiv:2107.12288","DOI:10.1137/21M1437573","arXiv:2510.19718"]):
 q['ss'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/'+ref+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 q['oa'+str(i)]='https://api.openalex.org/works/https://doi.org/'+(ref[4:] if ref.startswith('DOI:') else '10.48550/arXiv.'+ref[6:])
for i,term in enumerate(['"Erdos 1013"','"Erdős" AND "1013" AND "triangle"','"chromatic number" AND "triangle-free" AND "minimum order"','"consecutive" AND "triangle-free graphs" AND "chromatic"','"Ramsey" AND "triangle-free graphs" AND "chromatic"','"A292528"','"Erdos 1104"']):
 q['dc'+str(i)]='https://api.datacite.org/dois?query='+quote(term)+'&page%5Bsize%5D=100'
for i,term in enumerate(['1013','triangle-free chromatic','1104','chromatic number']):
 q['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+quote(term)
 q['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+quote(term)+'&per_page=100'
with concurrent.futures.ThreadPoolExecutor(4) as e:list(e.map(call,q.items()))
from bs4 import BeautifulSoup
for name in ['aixiv','mdisc','wikipedia','problem','forum','claims','inverse','forum2','daily','oeis']:
 if P.joinpath(name).exists():open(name+'.txt','w').write(BeautifulSoup(open(name).read(),'html.parser').get_text(' ',strip=True))
for i in range(3):
 if P.joinpath('oa'+str(i)).exists():
  m=json.load(open('oa'+str(i)))
  call(('citing'+str(i),'https://api.openalex.org/works?filter=cites:'+m['id'].split('/')[-1]+'&per_page=200'))
import pymupdf
for nm in P.glob('*.pdf'):
 try:
  d=pymupdf.open(nm)
  open(nm.stem+'.txt','w').write('\n'.join(p.get_text() for p in d))
 except Exception as e:print(nm,e)
