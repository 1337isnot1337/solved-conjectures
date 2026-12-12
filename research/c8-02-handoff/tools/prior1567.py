import os, requests, subprocess, concurrent.futures as F, json, sys, datetime, urllib.parse as u
os.makedirs("screen1567",exist_ok=True)
os.chdir("screen1567")
url={'article':'https://arxiv.org/pdf/2308.03528','survey':'https://lefttosolve.com/p/wp-vertex-coloring-game','doi':'https://api.crossref.org/works/10.1006/jctb.1998.1878','OA':'https://api.openalex.org/works/https://doi.org/10.1006/jctb.1998.1878','ss':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.1006/jctb.1998.1878/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','discoveries':'https://mathdiscoveries.org/','author':'https://lawrencehollom.com/','omega':'https://trureturing.org/','erdos':'https://www.erdosproblems.com/search?q=chromatic+game','day':'https://erdosproblemaday.com/','aixiv':'https://aixiv.online/','lee':'gh:repos/LeeMarshall1113/ai-math-results/releases?per_page=100'}
for j,q in enumerate(['"game chromatic number"','"vertex coloring game"','"vertex colouring game"']):
 url["data"+str(j)]='https://api.datacite.org/dois?page%5Bsize%5D=50&query='+u.quote(q)
for j,q in enumerate(['game chromatic number','vertex colouring game']):
 for a,b in [('hex','https://hexagonmath.org/api/v1/works?per_page=100&q='),('pal','https://data.palomar-registry.org/api/v1/results?q='),('arx','https://export.arxiv.org/api/query?max_results=50&search_query=all:')]:
  url[a+str(j)]=b+u.quote(('"'+q+'"') if a=='arx' else q)
for j,q in enumerate(['"game chromatic number" repo:the-omega-institute/trureturing repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards','"game chromatic number" repo:1337isnot1337/solved-conjectures','"wp-vertex-coloring-game"']):
 url["issue"+str(j)]='gh:search/issues?per_page=100&q='+u.quote(q)
url['repos']='gh:search/repositories?per_page=100&q='+u.quote('"game chromatic number"')
url.update({'ss2':'https://api.semanticscholar.org/graph/v1/paper/arXiv:2308.03528/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','other1':'gh:repos/Okidoki9903/unsolved-science/pulls/3692','other2':'gh:repos/lefttosolve2/open-math-agents/issues/244564','other3':'gh:repos/google-deepmind/formal-conjectures/issues/9366','other4':'gh:repos/AlecKriebel/Math/pulls/843','other5':'gh:repos/Okidoki9903/unsolved-science/pulls/3612','other6':'gh:repos/google-deepmind/formal-conjectures/issues/9367'})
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
