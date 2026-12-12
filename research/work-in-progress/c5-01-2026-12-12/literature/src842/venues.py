import requests,subprocess,os,re,concurrent.futures,urllib.parse as up,json
from pathlib import Path
api={'openalex':'https://api.openalex.org/works/https://doi.org/10.1016/j.disc.2025.114810','oap':'https://api.openalex.org/works/https://doi.org/10.48550/arxiv.2406.12118','ss':'https://api.semanticscholar.org/graph/v1/paper/arXiv:2406.12118/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','crossref':'https://api.crossref.org/works/10.1016/j.disc.2025.114810','arxiv':'https://arxiv.org/pdf/2406.12118','wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','oa':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','mathdiscoveries':'https://mathdiscoveries.org','ep':'https://www.erdosproblems.com/search?q=1-intersection','day':'https://erdosproblemaday.com','erdos':'https://www.ulam.ai/research','aixiv':'https://aixiv.online','openalexq':'https://api.openalex.org/works?search=%221-intersection%20graph%22&per_page=100'}
for i,s in enumerate(['"1-intersection graph"','"one-intersection graph"','"Blazsik" AND "Lemons"','creators.name:Blázsik','"2406.12118"','"1-intersection" AND hypergraph']):
 api['dc'+str(i)]='https://api.datacite.org/dois?query='+up.quote(s)+'&page%5Bsize%5D=50'
for i,s in enumerate(['1-intersection','Blázsik','one-intersection','2406.12118']):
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
