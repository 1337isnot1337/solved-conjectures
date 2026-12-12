from pathlib import Path
import requests, concurrent.futures as c,re,json,os,subprocess
from urllib.parse import quote
z={'gall':'https://zenodo.org/api/records/22984024','openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','ge':'https://arxiv.org/pdf/2606.03987','alon':'https://web.math.princeton.edu/~nalon/PDFS/l12.pdf','ss':'https://api.semanticscholar.org/graph/v1/paper/ARXIV:2606.03987/citations?fields=title,abstract,url,year&limit=500','ss2':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.1007/s00039-003-0404-7/citations?fields=title,abstract,url,year&limit=500','oa':'https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2606.03987','cr':'https://api.crossref.org/works?query.bibliographic=Equilateral%20sets%20Alon%20Pudlak&rows=5','md':'https://mathdiscoveries.org','gall2':'https://zenodo.org/records/22984024','zen':'https://api.datacite.org/dois/10.5281/zenodo.22984024'}
for i,q in enumerate(['Kusner','equilateral dimension','Manhattan equilateral','2606.03987','equidistant taxicab','equilateral sets']):
 for v,url in [('hex','https://hexagonmath.org/api/v1/works?per_page=100&q='),('pal','https://data.palomar-registry.org/api/v1/results?q='),('dc','https://api.datacite.org/dois?page%5Bsize%5D=70&query=')]:
  z[v+str(i)]=url+quote(q if v!='dc' else ('"'+q.replace(' ','" "')+'"'))
def run(z):
 k,url=z
 try:
  r=requests.get(url,timeout=48)
  Path(k).write_bytes(r.content)
  print(k,r.status_code,len(r.content),re.findall(r'.{0,15}(?:kusner|Manhattan|equilateral set|2606.03987).{0,45}',r.text if not r.content.startswith(b'%PDF') else '',re.I)[:1],flush=True)
  if k=='oa' and r.ok:run(('cit','https://api.openalex.org/works?per_page=200&filter=cites:'+r.json()['id'].split('/')[-1]))
  if k=='gall' and r.ok:
   for file in r.json().get('files',[]):
    if file['key'].endswith('.pdf'):run(('gallpdf',file['links']['self']))
  if k=='cr' and r.ok:
   for it in r.json()['message']['items']:
    if any(x.get('family','')=='Alon' for x in it.get('author',[])):
     print('Alon doi',it['DOI'],flush=True)
     run(('ss3','https://api.semanticscholar.org/graph/v1/paper/DOI:'+it['DOI']+'/citations?fields=title,abstract,url,year&limit=500'));break
 except Exception as e:print(k,str(e)[:100],flush=True)
list(c.ThreadPoolExecutor(3).map(run,z.items()))
