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
q={"cvb.pdf":"https://arxiv.org/pdf/1703.05149","yudetail":"https://aixiv.online/abs/2612.00130","cross":"https://api.crossref.org/works?query.title=packing%20graphs%20bounded%20codegree&rows=30"}
for i,ref in enumerate(["arXiv:1703.05149","arXiv:2607.17808","arXiv:2612.10346","arXiv:2612.05794","arXiv:2603.25453"]):
 q['ss'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/'+ref+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 q['oa'+str(i)]='https://api.openalex.org/works/https://doi.org/'+(ref[4:] if ref.startswith('DOI:') else '10.48550/arXiv.'+ref[6:])
for i,term in enumerate(['"graph packing" AND "codegree"','"graph packing" AND "logarithmic"','"packing graphs" AND "maximum degree"','"packing" AND "Bollobas" AND "Eldridge"','"graph packing" AND "K3,3"','"Ramsey" AND "size linear"','"packing" AND "triangle-free" AND "Allen"']):
 q['dc'+str(i)]='https://api.datacite.org/dois?query='+quote(term)+'&page%5Bsize%5D=100'
for i,term in enumerate(['packing graphs','graph packing','Bollobas Eldridge','packing codegree']):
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
