from pathlib import Path
import requests,re,json
from urllib.parse import quote
from concurrent.futures import ThreadPoolExecutor
from bs4 import BeautifulSoup as B
U={'oc':'https://api.opencitations.net/index/v2/citations/doi:10.1090/conm/065/891250','ss2':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.1090/conm/065/0891250/citations?fields=title,abstract,url,year&limit=1000','oeis':'https://oeis.org/A400028/internal','lit':'https://erdosproblems.ai/problems/600','wikia':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','mathlib-index':'https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/Triangle/Basic.html'}
for p in ['hex','pal','dc']:
 for i,t in enumerate(['600','Erdős 600','booksize','Ruzsa Szemerédi','book threshold','Erdős-Rothschild']):
  if p=='dc' and i==0:continue
  U[p+'-'+str(i)]={'hex':'https://hexagonmath.org/api/v1/works?q='+quote(t)+'&per_page=100','pal':'https://data.palomar-registry.org/api/v1/results?q='+quote(t),'dc':'https://api.datacite.org/dois?query='+quote('"'+t+'"')+'&page%5Bsize%5D=70'}[p]
def fu(x):
 k,u=x
 try:
  r=requests.get(u,timeout=21)
  Path(k).write_bytes(r.content)
  print(k,r.status_code,len(r.content))
 except Exception as e: print(k,str(e)[:70])
with ThreadPoolExecutor(4) as p:list(p.map(fu,U.items()))
for k in ('lit','oeis','aixiv','wikia','mathlib-index'):
 try:Path(k+'.txt').write_text(' '.join(B(Path(k).read_text(),'html.parser').stripped_strings))
 except:continue
for f in Path().glob("pal*"):
 try:t=json.load(open(f))['entries']
 except:continue
 for e in t:
  if re.search(r'booksize|bounded books|\b600\b|Erd.s.Rothschild|book threshold|Ruzsa.Szemer',str(e),re.I):print(f,str(e)[:204])
