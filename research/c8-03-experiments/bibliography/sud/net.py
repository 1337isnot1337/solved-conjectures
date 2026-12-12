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
q={a+'.pdf':'https://arxiv.org/pdf/'+b for a,b in [('lee','1505.04773v2'),('lin','2612.04043'),('sud','1002.0095')]}
q.update({'sud2.pdf':'https://people.math.ethz.ch/~sudakovb/erdos-ramsey-problem.pdf','sursud.pdf':'https://people.math.ethz.ch/~sudakovb/ramsey-survey.pdf','auth':'https://people.math.ethz.ch/~sudakovb/papers.html','linabs':'https://arxiv.org/abs/2612.04043','site':'https://www.erdosproblems.com/163','pr':'https://api.github.com/search/issues?q=repo%3Agoogle-deepmind%2Fformal-conjectures+ramsey+degeneracy'})
for i,ref in enumerate(["arXiv:2612.04043","arXiv:2612.02430","arXiv:1505.04773","arXiv:1002.0095"]):
 q['ss'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/'+ref+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 q['oa'+str(i)]='https://api.openalex.org/works/https://doi.org/10.48550/arXiv.'+ref[6:]
for i,term in enumerate(['"Ramsey" AND "degenerate graphs"','"Burr" AND "Erdős" AND "ramsey"','"Ramsey numbers of sparse graphs"','"2612.04043"', '"2612.02430"','"Ramsey numbers" AND "degeneracy"']):
 q['dc'+str(i)]='https://api.datacite.org/dois?query='+quote(term)+'&page%5Bsize%5D=100'
for i,term in enumerate(['degenerate graphs','Burr Erdős','2612.04043','Ramsey degeneracy']):
 q['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+quote(term)
 q['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+quote(term)+'&per_page=100'
with concurrent.futures.ThreadPoolExecutor(2) as e:list(e.map(call,q.items()))
from bs4 import BeautifulSoup
for name in ['site','linabs','auth']:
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
