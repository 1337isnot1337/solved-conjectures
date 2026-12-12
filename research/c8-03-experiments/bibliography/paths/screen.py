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
q={
 "ss":"https://api.semanticscholar.org/graph/v1/paper/arXiv:2506.19100/citations?fields=title,externalIds,publicationDate,abstract&limit=1000",
 "oa":"https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2506.19100",
 "oc":"https://api.opencitations.net/index/v2/citations/doi:10.48550/arXiv.2506.19100",
 "cl":"https://www.alexanderclow.com/publications","ca":"https://www.smcs.upei.ca/~brcameron/research.html",
 "rd":"https://www.erdosproblems.com/640","rf":"https://www.erdosproblems.com/forum/thread/640",
 "ep":"https://www.erdosproblemaday.com/report/640",
 "pre":"https://arxiv.org/pdf/2506.19100v1","aug":"https://arxiv.org/pdf/1412.8002",
 "ph":"https://raw.githubusercontent.com/shubhamphal/erdos-640/cb98b4011e3d76cce6ede393d3b137763625fe15/paper/erdos_640.tex",
 "ix":"https://aixiv.online/search?q=path-colour",
 "ob":"https://raw.githubusercontent.com/openai/math/main/CONTENTS.md",
 "ul":"https://www.ulam.ai/research/erdos640.pdf"}
for i,t in enumerate(['"path-colour" AND "Clow"','"chromatic" AND "path-perfect"','"Gyárfás" AND "path-colour"','"Erdős 640"','"2506.19100"','"Cameron" AND "path span" AND "chromatic"','"path-colour" AND "girth"','"path-color" AND "Sivaraman"','"chromatic" AND "cycle span"']):
 q['dc'+str(i)]='https://api.datacite.org/dois?query='+quote(t)+'&page%5Bsize%5D=100'
for i,t in enumerate(['path-colour','Erdos 640','path-perfect','chromatic path','2506.19100']):
 q['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+quote(t)
 q['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+quote(t)+'&per_page=100'
 q['cr'+str(i)]="https://api.crossref.org/works?rows=10&query.title="+quote(t)
with concurrent.futures.ThreadPoolExecutor(4) as e:list(e.map(call,q.items()))
if P.joinpath("oa").exists():
 wid=json.load(open("oa"))["id"].split("/")[-1]
 call(("ocites","https://api.openalex.org/works?filter=cites:"+wid+"&per_page=200"))
from bs4 import BeautifulSoup
for f in ["cl","ca","rd","rf","ep","ix"]:
 if P.joinpath(f).exists():open(f+'.txt','w').write(BeautifulSoup(open(f).read(),"html.parser").get_text("\n",strip=True))
if P.joinpath('ss').exists():
 for record in json.load(open('ss')).get("data",[]): print(record["citingPaper"]["title"])
