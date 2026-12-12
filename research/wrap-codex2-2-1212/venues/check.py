import requests, json, re, concurrent.futures as cf
from pathlib import Path
s='nearly bipartite'
z={'DataCite':'https://api.datacite.org/dois?query=%22nearly%20bipartite%22&page%5Bsize%5D=90','DataCite2':'https://api.datacite.org/dois?query=%22Gy%C3%A1rf%C3%A1s%22%20%22Fruit%20Salad%22&page%5Bsize%5D=50','SS':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.37236/1293/citations?fields=title,externalIds,publicationDate,abstract&limit=500','cross':'https://api.crossref.org/works/10.37236/1293','oa':'https://api.openalex.org/works/https://doi.org/10.37236/1293','oa2':'https://api.openalex.org/works?search=%22nearly+bipartite%22+gyarfas','hex':'https://hexagonmath.org/api/v1/works?q=nearly%20bipartite&per_page=100','pal':'https://data.palomar-registry.org/api/v1/results?q=nearly%20bipartite','openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','ai':'https://mathdiscoveries.org','authors':'https://users.renyi.hu/~gyarfas/Cikkek/ar2erdos.pdf','origin':'https://www.combinatorics.org/ojs/index.php/eljc/article/download/v4i1r8/pdf/','eprint':'https://www.combinatorics.org/ojs/index.php/eljc/article/view/v4i1r8','authorlist':'https://users.renyi.hu/~gyarfas/'}
def run(x):
 k,v=x
 try:
  t=requests.get(v,timeout=30)
  Path(k).write_bytes(t.content)
  print(k,t.status_code,len(t.content),re.findall(r'.{0,20}(?:nearly[ -]bipartite|fruit salad).{0,35}',t.text if not t.content.startswith(b'%PDF') else '',re.I)[:2],flush=True)
  if k=='oa' and t.ok: run(('cit','https://api.openalex.org/works?per_page=200&filter=cites:'+t.json()['id'].split('/')[-1]))
 except Exception as e:print(str(e)[:100])
list(cf.ThreadPoolExecutor(4).map(run,z.items()))
