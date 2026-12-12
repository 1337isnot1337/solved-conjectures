import concurrent.futures, json, re
from pathlib import Path
from urllib.parse import quote
import requests
from bs4 import BeautifulSoup

def get(kv):
 k,u=kv
 try:
  r=requests.get(u,timeout=45,headers={'User-Agent':'Mathematics source and status check/1.0'})
  print(k,r.status_code,len(r.content),flush=True)
  if r.ok and r.content:Path(k).write_bytes(r.content)
 except Exception as e:print(k,str(e)[:77],flush=True)

q={'journal.pdf':'https://real.mtak.hu/191052/1/s00220-022-04552-1.pdf','preprint.pdf':'https://arxiv.org/pdf/2205.06565','slides.pdf':'https://bencsf.github.io/cap2025slides/Borbenyi_PFW2503.pdf','tutte.pdf':'https://arxiv.org/pdf/2105.06798',
'ss':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.1007/s00220-022-04552-1/citations?fields=title,authors,externalIds,publicationDate,abstract&limit=1000',
'ss2':'https://api.semanticscholar.org/graph/v1/paper/arXiv:2105.06798/citations?fields=title,externalIds,publicationDate,abstract&limit=1000',
'oa':'https://api.openalex.org/works/https://doi.org/10.1007/s00220-022-04552-1',
'a':'https://bencsf.github.io/','b':'https://www.renyi.hu/~borbenyi/research.html','c':'https://csikvarip.web.elte.hu/','d':'https://csikvarip.web.elte.hu/publications.html','ix':'https://aixiv.online/search?q=random-cluster','ob':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','md':'https://mathdiscoveries.org/','owl':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','tut':'https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2105.06798'}
for i,term in enumerate(['"random cluster" AND "regular graphs"','"Potts" AND "girth"','"Tutte" AND "regular graphs"','"2205.06565"','"random cluster" AND "Bencs"','"random-cluster" AND "free energy"','"Borbenyi" AND "regular"','creators.name:Bencs','"random cluster" AND "locally tree like"']):
 q['dc'+str(i)]='https://api.datacite.org/dois?query='+quote(term)+'&page%5Bsize%5D=100'
for i,term in enumerate(['random cluster model on regular graphs','Borbenyi','2205.06565','Tutte polynomials of regular graphs','random cluster','Bencs']):
 q['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+quote(term)+'&per_page=100'
 q['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+quote(term)
 if i<4:q['cr'+str(i)]='https://api.crossref.org/works?rows=24&query.title='+quote(term)
with concurrent.futures.ThreadPoolExecutor(3) as pool:list(pool.map(get,q.items()))
for f in ['oa','tut']:
 if Path(f).exists():
  wid=json.loads(Path(f).read_text())['id'].split('/')[-1]
  get(('cites'+f,'https://api.openalex.org/works?filter=cites:'+wid+'&per_page=200'))
for f in ('a','b','c','d','ix','md','owl'):
 if Path(f).exists():Path(f+'.txt').write_text(BeautifulSoup(Path(f).read_bytes(),'html.parser').get_text('\n',strip=True))
for f in ('ss','ss2'):
 if Path(f).exists():
  for row in json.loads(Path(f).read_text()).get('data',[]):print(f,row['citingPaper']['title'])
for f in sorted(Path('.').glob("dc*")):
 for a in json.load(open(f))['data']:
  t=a['attributes']['titles'][0]['title']
  if re.search(r'tutte|cluster|potts|regular graph|large girth|local[ly]* tree',t,re.I):print(f,a['id'],t[:116])
