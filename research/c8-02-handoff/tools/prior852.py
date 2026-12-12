import os, requests, subprocess, concurrent.futures as F, json, sys, datetime, urllib.parse as u
os.makedirs("screen852",exist_ok=True)
os.chdir("screen852")
url={'article':'https://real.mtak.hu/162638/1/98.pdf','survey':'https://users.renyi.hu/~gyarfas/Cikkek/182_jcd1.pdf','doi':'https://api.crossref.org/works/10.37236/1293','OA':'https://api.openalex.org/works/https://doi.org/10.37236/1293','ss':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.37236/1293/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','discoveries':'https://mathdiscoveries.org/','author':'https://users.renyi.hu/~gyarfas/','omega':'https://trureturing.org/','erdos':'https://www.erdosproblems.com/search?q=Steiner','day':'https://erdosproblemaday.com/','aixiv':'https://aixiv.online/','lee':'gh:repos/LeeMarshall1113/ai-math-results/releases?per_page=100'}
for j,q in enumerate(['"Steiner triple systems" "sail"','"sail" Sárközy','"monochromatic sail"']):
 url["data"+str(j)]='https://api.datacite.org/dois?page%5Bsize%5D=50&query='+u.quote(q)
for j,q in enumerate(["Steiner triple systems",'monochromatic sail']):
 for a,b in [('hex','https://hexagonmath.org/api/v1/works?per_page=100&q='),('pal','https://data.palomar-registry.org/api/v1/results?q='),('arx','https://export.arxiv.org/api/query?max_results=50&search_query=all:')]:
  url[a+str(j)]=b+u.quote(('"'+q+'"') if a=='arx' else q)
for j,q in enumerate(['"Steiner triple systems" "sail" repo:the-omega-institute/trureturing repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards','"Steiner triple systems" "sail" repo:1337isnot1337/solved-conjectures','"Steiner" "sail" "Sárközy"']):
 url["issue"+str(j)]='gh:search/issues?per_page=100&q='+u.quote(q)
url['repos']='gh:search/repositories?per_page=100&q='+u.quote('"Steiner triple systems" "sail"')
for i in ["OA","doi","ss"]:del url[i]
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
