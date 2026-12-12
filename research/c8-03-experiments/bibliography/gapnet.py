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
q={"problem":"https://www.erdosproblems.com/544","forum":"https://www.erdosproblems.com/forum/thread/544","claims":"https://www.erdosproblems.com/forum/thread/544/proof-claims","inverse":"https://aixiv.online/problems/erdos-544","forum2":"https://www.erdosproblems.com/forum/thread/165","daily":"https://www.erdosproblemaday.com/report/544","formal":"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/544.lean","ulam.pdf":"https://www.ulam.ai/research/erdos544.pdf","oeis":"https://oeis.org/A000791","zxr.pdf":"https://arxiv.org/pdf/1507.01133","primary.pdf":"https://users.renyi.hu/~p_erdos/1981-32.pdf","befs.pdf":"https://users.renyi.hu/~p_erdos/1989-21.pdf","srn.pdf":"https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf","oc":"https://api.opencitations.net/index/v2/citations/doi:10.1016/j.dam.2016.06.003","cr":"https://api.crossref.org/works/10.1016/j.dam.2016.06.003","zabs":"https://arxiv.org/abs/1507.01133"}
for i,ref in enumerate(["arXiv:1507.01133","DOI:10.1016/j.dam.2016.06.003","arXiv:2510.19718"]):
 q['ss'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/'+ref+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 q['oa'+str(i)]='https://api.openalex.org/works/https://doi.org/'+(ref[4:] if ref.startswith('DOI:') else '10.48550/arXiv.'+ref[6:])
for i,term in enumerate(['"Erdos 544"','"Erdős" AND "544" AND "Ramsey"','"consecutive Ramsey"','"difference" AND "Ramsey numbers" AND "triangle"','"Ramsey gaps"','"Zhu" AND "Radziszowski" AND "Ramsey"','"Erdős" AND "Sós" AND "gap"']):
 q['dc'+str(i)]='https://api.datacite.org/dois?query='+quote(term)+'&page%5Bsize%5D=100'
for i,term in enumerate(['544','Ramsey numbers','Ramsey gap','consecutive Ramsey']):
 q['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+quote(term)
 q['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+quote(term)+'&per_page=100'
with concurrent.futures.ThreadPoolExecutor(4) as e:list(e.map(call,q.items()))
from bs4 import BeautifulSoup
for name in ['problem','forum','claims','inverse','forum2','daily','oeis']:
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
