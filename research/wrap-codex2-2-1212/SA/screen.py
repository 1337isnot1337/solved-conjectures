from pathlib import Path
import requests, concurrent.futures as c,re,json,os,subprocess
from urllib.parse import quote
z={'openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','md':'https://mathdiscoveries.org','cr':'https://api.crossref.org/works?query.bibliographic=sail%20Ramsey%20Steiner%20triple%20systems%20Sarkozy%20Gyarfas&rows=50','arx':'https://export.arxiv.org/api/query?search_query=all:%22Steiner%20triple%20systems%22+OR+all:%22monochromatic%20sail%22&sortBy=submittedDate&sortOrder=descending&max_results=100'}
for i,arx in enumerate([]):
 z['main'+str(i)]='https://arxiv.org/pdf/'+arx+'v1'
 z['ss'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/ARXIV:'+arx+'/citations?fields=title,abstract,url,year&limit=500'
 z['oa'+str(i)]='https://api.openalex.org/works/https://doi.org/10.48550/arXiv.'+arx
for i,doi in enumerate(['10.1002/jcd.21585']):
 z['sdoi'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/DOI:'+doi+'/citations?fields=title,abstract,url,year&limit=500'
 z['oad'+str(i)]='https://api.openalex.org/works/https://doi.org/'+doi
for i,q in enumerate(['Steiner triple sail','monochromatic sail','Ramsey theory on Steiner triples','Sarkozy sail','Granath Gyarfas Hardee','admissible matchings','sail t-Ramsey','10.1002/jcd.21585','Steiner triple fan Ramsey']):
 for v,url in [('hex','https://hexagonmath.org/api/v1/works?per_page=100&q='),('pal','https://data.palomar-registry.org/api/v1/results?q='),('dc','https://api.datacite.org/dois?page%5Bsize%5D=80&query=')]:
  z[v+str(i)]=url+quote(q if v!='dc' else ('"'+q.replace(' ','" "')+'"'))
z.update(dict(absv="https://real.mtak.hu/162638/1/98.pdf",cd="https://api.crossref.org/works/10.1002/jcd.21585",wf="https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics",tci="https://trureturing.org",aix="https://aixiv.online",epd="https://erdosproblemaday.com",oa2="https://api.openalex.org/works?search=monochromatic%20sail%20Steiner%20triple"))
def run(z):
 k,url=z
 try:
  r=requests.get(url,timeout=50)
  Path(k).write_bytes(r.content)
  print(k,r.status_code,len(r.content),re.findall(r'.{0,15}(?:sail|jcd.21585|S.rk.zy|Granath).{0,45}',r.text if not r.content.startswith(b'%PDF') else '',re.I)[:1],flush=True)
  if k.startswith(('oad','oa0')) and r.ok:run(('cit'+k,'https://api.openalex.org/works?per_page=200&filter=cites:'+r.json()['id'].split('/')[-1]))
 except Exception as e: print(k,str(e)[:100],flush=True)
list(c.ThreadPoolExecutor(4).map(run,z.items()))
