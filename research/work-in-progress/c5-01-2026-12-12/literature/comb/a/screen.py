import requests,concurrent.futures as cf
from urllib.parse import quote
from pathlib import Path
def get(it):
 i,link=it
 try:
  a=requests.get(link,timeout=19)
  Path(i).write_bytes(a.content)
  print(i,a.status_code,len(a.content),flush=True)
 except Exception as e:print(i,type(e).__name__,flush=True)
q=["Hasse diagrams","cover graph chromatic","induced caterpillar","hairy path","comb Gyárfás","2407.16882","10.5802/igt.17","Yuditsky","Gyárfás-Sumner","word-representable triangle-free"]
u={}
for j,t in enumerate(q):
 x=quote(t)
 u['dc'+str(j)]='https://api.datacite.org/dois?query='+x+'&page%5Bsize%5D=40'
 u['hx'+str(j)]='https://hexagonmath.org/api/v1/works?per_page=80&q='+x
 u['pa'+str(j)]='https://data.palomar-registry.org/api/v1/results?q='+x
for j,k in enumerate(['2407.16882','2611.06699','2607.23754']):
 u['ss'+str(j)]='https://api.semanticscholar.org/graph/v1/paper/arXiv:'+k+'/citations?fields=title,externalIds,publicationDate&limit=80'
 u['oa'+str(j)]='https://api.openalex.org/works/https://doi.org/10.48550/arXiv.'+k
 u['oc'+str(j)]='https://api.opencitations.net/index/v2/citations/doi:10.48550/arXiv.'+k
u['cross']='https://api.crossref.org/works?query.title=Gyarfas-Sumner%20trees&rows=40'
u['xiv']='https://export.arxiv.org/api/query?search_query=all:%22Gy%C3%A1rf%C3%A1s-Sumner%22&max_results=80'
u['prob']='https://www.erdosproblems.com/738'
u.update({'opena':'https://api.openalex.org/works?search=Hasse%20diagrams%20chromatic%20number%20induced%20trees&per-page=100','authors':'https://jamiedavies.org/','author2':'https://www.yelenayuditsky.com/','auth3':'https://web.math.princeton.edu/~pds/papers/','ss3':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.5802/igt.17/citations?fields=title,externalIds&limit=100','oa3':'https://api.openalex.org/works/https://doi.org/10.5802/igt.17','oc3':'https://api.opencitations.net/index/v2/citations/doi:10.5802/igt.17','oarc':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','omega':'https://trureturing.org/research','aix':'https://aixiv.online/search?q=Hasse%20diagrams','ar2':'https://export.arxiv.org/api/query?search_query=all:%22Hasse%20diagrams%22&max_results=100'})
with cf.ThreadPoolExecutor(4) as p:list(p.map(get,u.items()))
