from pathlib import Path
import requests, concurrent.futures as c,re,json,os,subprocess
from urllib.parse import quote
z={'openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','md':'https://mathdiscoveries.org','cr':'https://api.crossref.org/works?query.bibliographic=Blazsik%20Lemons%20hypergraph%20intersection&rows=50','arx':'https://export.arxiv.org/api/query?search_query=all:%221-intersection%20hypergraph%22+OR+all:%22one-intersection%20graph%22&sortBy=submittedDate&sortOrder=descending&max_results=100'}
for i,arx in enumerate(['2406.12118']):
 z['main'+str(i)]='https://arxiv.org/pdf/'+arx+'v1'
 z['ss'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/ARXIV:'+arx+'/citations?fields=title,abstract,url,year&limit=500'
 z['oa'+str(i)]='https://api.openalex.org/works/https://doi.org/10.48550/arXiv.'+arx
for i,doi in enumerate(['10.1016/j.disc.2025.114810']):
 z['sdoi'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/DOI:'+doi+'/citations?fields=title,abstract,url,year&limit=500'
 z['oad'+str(i)]='https://api.openalex.org/works/https://doi.org/'+doi
for i,q in enumerate(['Blazsik Lemons','one-intersection graph','1-intersection graph','2406.12118','Blázsik Lemons','Gyarfas Riasanovsky Sherman-Bennett','hypergraph intersection chromatic','10.1016/j.disc.2025.114810']):
 for v,url in [('hex','https://hexagonmath.org/api/v1/works?per_page=100&q='),('pal','https://data.palomar-registry.org/api/v1/results?q='),('dc','https://api.datacite.org/dois?page%5Bsize%5D=80&query=')]:
  z[v+str(i)]=url+quote(q if v!='dc' else ('"'+q.replace(' ','" "')+'"'))
z.update(dict(absv="https://arxiv.org/abs/2406.12118",cd="https://api.crossref.org/works/10.1016/j.disc.2025.114810",wf="https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics",tci="https://trureturing.org",aix="https://aixiv.online",epd="https://erdosproblemaday.com",oa2="https://api.openalex.org/works?search=1-intersection%20graph%20hypergraph%20coloring"))
def run(z):
 k,url=z
 try:
  r=requests.get(url,timeout=50)
  Path(k).write_bytes(r.content)
  print(k,r.status_code,len(r.content),re.findall(r'.{0,15}(?:Bl.zsik|1-intersection|one-intersection|2406.12118).{0,45}',r.text if not r.content.startswith(b'%PDF') else '',re.I)[:1],flush=True)
  if k in ['oa0','oad0'] and r.ok:run(('cit'+k,'https://api.openalex.org/works?per_page=200&filter=cites:'+r.json()['id'].split('/')[-1]))
 except Exception as e: print(k,str(e)[:100],flush=True)
list(c.ThreadPoolExecutor(4).map(run,z.items()))
