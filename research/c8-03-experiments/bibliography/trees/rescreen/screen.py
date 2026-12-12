import requests,concurrent.futures,os,json,pathlib,time,sys
from urllib.parse import quote
P=pathlib.Path('.')
def call(pair):
 k,u=pair
 try:
  r=requests.get(u,timeout=32,headers={'User-Agent':'research-scope-check/1.0 (public mathematical scholarship)'})
  if r.ok and len(r.content)>0:(P/k).write_bytes(r.content)
  print(k,r.status_code,len(r.content),flush=True)
 except Exception as e:print(k,str(e)[:95])
q={
 "ss":"https://api.semanticscholar.org/graph/v1/paper/DOI:10.1016/j.disc.2016.08.029/citations?fields=title,externalIds,publicationDate,abstract&limit=1000",
 "oa":"https://api.openalex.org/works/https://doi.org/10.1016/j.disc.2016.08.029",
 "oc":"https://api.opencitations.net/index/v2/citations/doi:10.1016/j.disc.2016.08.029",
 "a":"https://users.renyi.hu/~gyarfas/","b":"https://mshermanbennett.github.io/","c":"https://www.riasanovsky.com/",
 "pre":"https://arxiv.org/pdf/1509.00551","ix":"https://aixiv.online/search?q=chromatic+Ramsey",
 "ob":"https://raw.githubusercontent.com/openai/math/main/CONTENTS.md","ff":"https://api.github.com/search/issues?q="+quote('repo:google-deepmind/formal-conjectures "chromatic Ramsey"'),
 "af":"https://api.github.com/search/issues?q="+quote('repo:google-deepmind/formal-conjectures "hypertree"')}
for i,t in enumerate(['"chromatic Ramsey" AND "tree"','"chromatic Ramsey" AND "hypergraphs"','"1509.00551"','"Sherman-Bennett" AND "Gyarfas"','"T-free" AND "hypertrees"','"embedding hypertrees"']):
 q['dc'+str(i)]='https://api.datacite.org/dois?query='+quote(t)+'&page%5Bsize%5D=90'
for i,t in enumerate(['chromatic Ramsey','tree Ramsey','embedding hypertrees','1509.00551']):
 q['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+quote(t)
 q['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+quote(t)+'&per_page=100'
 q['cr'+str(i)]="https://api.crossref.org/works?rows=12&query.title="+quote(t)
with concurrent.futures.ThreadPoolExecutor(3) as e:list(e.map(call,q.items()))
if P.joinpath("oa").exists():
 wid=json.load(open("oa"))["id"].split("/")[-1]
 call(("ocites","https://api.openalex.org/works?filter=cites:"+wid+"&per_page=200"))
from bs4 import BeautifulSoup
for f in ["a","b","c","ix"]:
 if P.joinpath(f).exists():open(f+'.txt','w').write(BeautifulSoup(open(f,"rb").read(),"html.parser").get_text("\n",strip=True))
if P.joinpath('ss').exists():
 for z in json.load(open("ss")).get('data',[]):print("cites",z['citingPaper']['title'])
for p in P.glob('dc*'):
 for a in json.load(open(p))['data']:
  s=a['attributes']['titles'][0]['title']
  if 'ramsey' in s.lower() or 'hypertree' in s.lower(): print(p,a['id'],s[:105])
