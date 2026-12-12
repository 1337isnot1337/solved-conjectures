import os, requests, subprocess, concurrent.futures as F, json, sys, datetime, urllib.parse as u
os.makedirs("screen1508",exist_ok=True)
os.chdir("screen1508")
url={'article':'https://arxiv.org/pdf/2110.05230','survey':'https://arxiv.org/pdf/2611.20504','doi':'https://api.crossref.org/works/10.1002/rsa.21181','OA':'https://api.openalex.org/works/https://doi.org/10.1002/rsa.21181','ss':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.1002/rsa.21181/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','discoveries':'https://mathdiscoveries.org/','author':'https://www.math.ru.nl/~rosskang/','omega':'https://trureturing.org/','erdos':'https://www.erdosproblems.com/search?q=chromatic+game','day':'https://erdosproblemaday.com/','aixiv':'https://aixiv.online/','lee':'gh:repos/LeeMarshall1113/ai-math-results/releases?per_page=100'}
for j,q in enumerate(['"correspondence packing"','"list packing"','"packing list-colorings"']):
 url["data"+str(j)]='https://api.datacite.org/dois?page%5Bsize%5D=50&query='+u.quote(q)
for j,q in enumerate(['correspondence packing','packing list-colorings']):
 for a,b in [('hex','https://hexagonmath.org/api/v1/works?per_page=100&q='),('pal','https://data.palomar-registry.org/api/v1/results?q='),('arx','https://export.arxiv.org/api/query?max_results=50&search_query=all:')]:
  url[a+str(j)]=b+u.quote(('"'+q+'"') if a=='arx' else q)
for j,q in enumerate(['"correspondence packing" repo:the-omega-institute/trureturing repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards','"correspondence packing" repo:1337isnot1337/solved-conjectures','"2110.05230"']):
 url["issue"+str(j)]='gh:search/issues?per_page=100&q='+u.quote(q)
url['repos']='gh:search/repositories?per_page=100&q='+u.quote('"correspondence packing"')
url.update({'ss2':'https://api.semanticscholar.org/graph/v1/paper/arXiv:2110.05230/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'})
def save(k):
 f=k+'.res'
 if os.path.exists(f):return
 try:
  if url[k].startswith('gh:'):
   p=subprocess.run(['gh','api',url[k][3:]],capture_output=True,timeout=40)
   if p.returncode!=0:print(k,p.stderr[:120],flush=True);return
   data=p.stdout
  else:
   r=requests.get(url[k],timeout=20)
   if r.status_code!=200:print(k,r.status_code,flush=True);return
   data=r.content
  open(f,'wb').write(data)
  print(k,len(data),flush=True)
 except Exception as e:print(k,str(e)[:125],flush=True)
with F.ThreadPoolExecutor(max_workers=4) as ex: list(ex.map(save,url))
