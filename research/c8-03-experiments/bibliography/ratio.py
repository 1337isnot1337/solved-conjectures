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
q={"problem":"https://www.erdosproblems.com/1013","forum":"https://www.erdosproblems.com/forum/thread/1013","claims":"https://www.erdosproblems.com/forum/thread/1013/proof-claims","inverse":"https://www.erdosproblems.com/1104","forum2":"https://www.erdosproblems.com/forum/thread/1104","r3":"https://www.erdosproblems.com/92","daily":"https://www.erdosproblemaday.com/report/1013","formal":"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/1013.lean","ulam.pdf":"https://www.ulam.ai/research/erdos1013.pdf","oeis":"https://oeis.org/A292528","irreg":"https://raw.githubusercontent.com/irreg/triangle-free-chromatic/main/README.md","davies.pdf":"https://arxiv.org/pdf/2107.12288","hhkp.pdf":"https://arxiv.org/pdf/2510.19718","exoo.pdf":"https://files.core.ac.uk/download/pdf/275704653.pdf"}
for i,ref in enumerate(["arXiv:2107.12288","arXiv:2510.19718","arXiv:1707.07581","DOI:10.3195/9781439865006-3"][:3]):
 q['ss'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/'+ref+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 q['oa'+str(i)]='https://api.openalex.org/works/https://doi.org/10.48550/arXiv.'+ref[6:]
for i,term in enumerate(['"Erdos 1013"','"Erdős" AND "1013" AND "triangle"','"triangle-free" AND "chromatic" AND ("ratio" OR "minimum order")','"triangle-free chromatic"','"chromatic" AND "1104"','"Jensen" AND "chromatic" AND "triangle-free"','"Erdos 1104"']):
 q['dc'+str(i)]='https://api.datacite.org/dois?query='+quote(term)+'&page%5Bsize%5D=100'
for i,term in enumerate(['1013','1104','triangle-free chromatic','triangle-free graphs']):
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
