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
q={"problem":"https://www.erdosproblems.com/567","forum":"https://www.erdosproblems.com/forum/thread/567","claims":"https://www.erdosproblems.com/forum/thread/567/proof-claims","inverse":"https://aixiv.online/problems/erdos-567","forum2":"https://lefttosolve.com/p/Erdos567.erdos_567.parts.ii","daily":"https://www.erdosproblemaday.com/report/567","formal":"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/567.lean","ulam.pdf":"https://www.ulam.ai/research/erdos567.pdf","oeis":"https://doi.org/10.1017/S096354830000078X","main.pdf":"https://arxiv.org/pdf/2603.25453","p.pdf":"https://revistas.usp.br/resenhasimeusp/article/download/74798/78366/0","bgs.pdf":"https://arxiv.org/pdf/2202.10388","wig.pdf":"https://arxiv.org/pdf/2409.05931","hh.pdf":"https://hexagonmath.org/pdf/2611.00786v1","yu1":"https://aixiv.online/abs/2612.00130","yu2":"https://aixiv.online/abs/2612.00276","demin":"https://zenodo.org/api/records/25081176","oc":"https://api.opencitations.net/index/v2/citations/doi:10.1017/S096354830000078X","cr":"https://api.crossref.org/works/10.1017/S096354830000078X","zabs":"https://arxiv.org/abs/2603.25453"}
for i,ref in enumerate(["arXiv:2603.25453","DOI:10.1017/S096354830000078X","arXiv:2202.10388","arXiv:2409.05931","DOI:10.1137/22M1481713"]):
 q['ss'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/'+ref+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 q['oa'+str(i)]='https://api.openalex.org/works/https://doi.org/'+(ref[4:] if ref.startswith('DOI:') else '10.48550/arXiv.'+ref[6:])
for i,term in enumerate(['"Erdos 567"','"Erdős" AND "567" AND "Ramsey"','"Ramsey size-linear"','"Ramsey" AND "K3,3"','"Ramsey" AND "size linear"','"Hng" AND "Lamaison" AND "Ramsey"','"Erdős" AND "norm graph"']):
 q['dc'+str(i)]='https://api.datacite.org/dois?query='+quote(term)+'&page%5Bsize%5D=100'
for i,term in enumerate(['567','Ramsey size-linear','K3,3','norm graphs']):
 q['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+quote(term)
 q['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+quote(term)+'&per_page=100'
with concurrent.futures.ThreadPoolExecutor(4) as e:list(e.map(call,q.items()))
from bs4 import BeautifulSoup
for name in ['problem','forum','claims','inverse','forum2','daily','oeis']:
 if P.joinpath(name).exists():open(name+'.txt','w').write(BeautifulSoup(open(name).read(),'html.parser').get_text(' ',strip=True))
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
