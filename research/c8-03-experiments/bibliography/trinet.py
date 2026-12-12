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
q={"ssabss":"https://api.semanticscholar.org/graph/v1/paper/arXiv:2607.17808/citations?fields=title,externalIds,publicationDate,abstract&limit=1000","sskl":"https://api.semanticscholar.org/graph/v1/paper/arXiv:2612.10346/citations?fields=title,externalIds,publicationDate,abstract&limit=1000","allen":"https://www.maths.lse.ac.uk/Personal/jozef/","sud":"https://people.math.ethz.ch/~sudakov/papers.html","jul":"https://personal.lse.ac.uk/boettche/","rd":"https://www.erdosproblems.com/1035","rdforum":"https://www.erdosproblems.com/forum/thread/1035","ocabss":"https://api.opencitations.net/index/v2/citations/doi:10.48550/arXiv.2607.17808"}
for i,t in enumerate(['"triangle-free" AND "packing" AND "Sudakov"','"Kang" AND "packing threshold"','"Bollobas-Eldridge-Catlin"','"Bollobás–Eldridge–Catlin"','"packing graphs" AND "triangle-free"','"triangle-free packing"','"graph packing" AND "logarithmic"','"2607.17808"','"locally sparse" AND "graph packing"']):
 q['tridc'+str(i)]='https://api.datacite.org/dois?query='+quote(t)+'&page%5Bsize%5D=100'
for i,t in enumerate(['triangle-free packing','2607.17808','packing threshold','BEC conjecture']):
 q['tripal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+quote(t)
 q['trihex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+quote(t)+'&per_page=100'
with concurrent.futures.ThreadPoolExecutor(4) as e:list(e.map(call,q.items()))
from bs4 import BeautifulSoup
for f in ["allen","sud","jul","rd","rdforum"]:
 if P.joinpath(f).exists():open(f+'.txt','w').write(BeautifulSoup(open(f).read(),"html.parser").get_text("\n",strip=True))
for f in ["ssabss","sskl"]:
 if P.joinpath(f).exists():
  for record in json.load(open(f)).get("data",[]): print(record["citingPaper"]["title"])
