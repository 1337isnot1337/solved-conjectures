import requests, json, re, concurrent.futures as cf
from pathlib import Path
s='nearly bipartite'
z={'DataCite':'https://api.datacite.org/dois?query=%22conditional%20mutual%20information%22&page%5Bsize%5D=90','DataCite2':'https://api.datacite.org/dois?query=%22Steinke%22%20%22Zakynthinou%22&page%5Bsize%5D=50','SS':'https://api.semanticscholar.org/graph/v1/paper/arXiv:2001.09122/citations?fields=title,externalIds,publicationDate,abstract&limit=500','cross':'https://api.crossref.org/works/10.48550/arXiv.2001.09122','oa':'https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2001.09122','oa2':'https://api.openalex.org/works?search=%22conditional+mutual+information%22+Zakynthinou','hex':'https://hexagonmath.org/api/v1/works?q=conditional%20mutual%20information&per_page=100','pal':'https://data.palomar-registry.org/api/v1/results?q=conditional%20mutual%20information','openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','authors':'https://differentialprivacy.org/colt2020/','origin':'https://proceedings.mlr.press/v125/steinke20b/steinke20b.pdf','eprint':'https://arxiv.org/abs/2001.09122','authorlist':'https://thomas-steinke.net/','ai':'https://mathdiscoveries.org','pal2':'https://data.palomar-registry.org/api/v1/results?q=zakynthinou','hex2':'https://hexagonmath.org/api/v1/works?q=Zakynthinou&per_page=100'}
def run(x):
 k,v=x
 try:
  t=requests.get(v,timeout=30)
  Path(k).write_bytes(t.content)
  print(k,t.status_code,len(t.content),re.findall(r'.{0,20}(?:zakynthinou|conditional mutual information).{0,35}',t.text if not t.content.startswith(b'%PDF') else '',re.I)[:2],flush=True)
  if k=='oa' and t.ok: run(('cit','https://api.openalex.org/works?per_page=200&filter=cites:'+t.json()['id'].split('/')[-1]))
 except Exception as e:print(str(e)[:100])
list(cf.ThreadPoolExecutor(4).map(run,z.items()))
