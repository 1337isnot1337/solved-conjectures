import requests,subprocess,os,re,concurrent.futures,urllib.parse as up,json
from pathlib import Path
api={'survey':'https://users.monash.edu.au/~iwanless/papers/permsurveyLAA.pdf','goyal':'https://raw.githubusercontent.com/dvgyl/math-and-theory/main/papers/mathematics/gyires/paper.tex','lavi':'https://yair-lavi.com/mincs-list/conjecture-20/index.html','schubr':'https://api.datacite.org/dois/10.5281/zenodo.25030498','ss':'https://api.semanticscholar.org/graph/v1/paper/search?query=Gyires%20permanent&fields=title,externalIds,publicationDate,abstract&limit=100','openalexq':'https://api.openalex.org/works?search=Gyires%20permanent&per_page=100','crossref':'https://api.crossref.org/works?query.bibliographic=Gyires+permanent+doubly+stochastic+matrix&rows=40','xiv':'https://export.arxiv.org/api/query?search_query=all:Gyires&max_results=30'}
for i,s in enumerate(['"Gyires" AND "permanent"','"Gyires"','"permanent ratio"','"Gram permanent"','"Gyires conjecture"','"Gyires inequality"','"Schubr" AND "permanent"']):
 api['dc'+str(i)]='https://api.datacite.org/dois?query='+up.quote(s)+'&page%5Bsize%5D=50'
for i,s in enumerate(['Gyires','Minc 20','Gram permanent','permanent ratio','doubly stochastic']):
 api['hex'+str(i)]='https://hexagonmath.org/api/v1/works?per_page=100&q='+up.quote(s)
 api['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+up.quote(s)
def get(k):
 try:
  r=requests.get(api[k],timeout=25); Path(k).write_bytes(r.content)
  print(k, r.status_code,len(r.content),flush=True)
  if k in ['openalex','oap'] and r.ok:
   j=r.json(); print(j['display_name'],j['cited_by_count']);api[k+'c']='https://api.openalex.org/works?filter=cites:'+j['id'].split('/')[-1];get(k+'c')
 except Exception as e: print(k,str(e)[:100],flush=True)
with concurrent.futures.ThreadPoolExecutor(4) as ex: list(ex.map(get,list(api)))
