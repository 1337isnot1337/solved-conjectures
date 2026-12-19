from pathlib import Path
import requests, concurrent.futures as c,re,json,os,subprocess
from urllib.parse import quote
z={'openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','md':'https://mathdiscoveries.org','cr':'https://api.crossref.org/works?query.bibliographic=majority%20coloring%20digraph%20tournament&rows=50','arx':'https://export.arxiv.org/api/query?search_query=all:%22majority%20coloring%22+OR+all:%22majority%20colouring%22&sortBy=submittedDate&sortOrder=descending&max_results=100'}
for i,arx in enumerate(['1608.03040','2610.11997']):
 z['main'+str(i)]='https://arxiv.org/pdf/'+arx+'v1'
 z['ss'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/ARXIV:'+arx+'/citations?fields=title,abstract,url,year&limit=500'
 z['oa'+str(i)]='https://api.openalex.org/works/https://doi.org/10.48550/arXiv.'+arx
for i,doi in enumerate(['10.37236/6410','10.1016/j.procs.2025.10.288']):
 z['sdoi'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/DOI:'+doi+'/citations?fields=title,abstract,url,year&limit=500'
 z['oad'+str(i)]='https://api.openalex.org/works/https://doi.org/'+doi
for i,q in enumerate(['majority coloring','majority colouring','majority 3-colouring','majority 3-coloring','majority digraphs','tournament majority coloring','1608.03040','Kreutzer Oum Seymour']):
 for v,url in [('hex','https://hexagonmath.org/api/v1/works?per_page=100&q='),('pal','https://data.palomar-registry.org/api/v1/results?q='),('dc','https://api.datacite.org/dois?page%5Bsize%5D=80&query=')]:
  z[v+str(i)]=url+quote(q if v!='dc' else ('"'+q.replace(' ','" "')+'"'))
def run(z):
 k,url=z
 try:
  r=requests.get(url,timeout=50)
  Path(k).write_bytes(r.content)
  print(k,r.status_code,len(r.content),re.findall(r'.{0,15}(?:majority[ -]([23][- ]?)?colou?r|1608.03040).{0,45}',r.text if not r.content.startswith(b'%PDF') else '',re.I)[:1],flush=True)
  if k.startswith('oa') and r.ok:run(('cit'+k,'https://api.openalex.org/works?per_page=200&filter=cites:'+r.json()['id'].split('/')[-1]))
 except Exception as e: print(k,str(e)[:100],flush=True)
list(c.ThreadPoolExecutor(2).map(run, [(k,v) for k,v in z.items() if not Path(k).exists() and k!="oa0"]))
