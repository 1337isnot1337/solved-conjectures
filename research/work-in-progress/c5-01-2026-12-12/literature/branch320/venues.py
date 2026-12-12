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
q=['Gyárfás-Sumner','Gyarfas Sumner','Gyárfás Sumner conjecture','induced trees chromatic','trees stable sets','2611.06699','Erdős 738','fractional Gyárfás']
u={}
for j,t in enumerate(q):
 x=quote(t)
 u['dc'+str(j)]='https://api.datacite.org/dois?query='+x+'&page%5Bsize%5D=40'
 u['hx'+str(j)]='https://hexagonmath.org/api/v1/works?per_page=80&q='+x
 u['pa'+str(j)]='https://data.palomar-registry.org/api/v1/results?q='+x
for j,k in enumerate(['2611.06699','2409.09397','2302.08922','2611.41156']):
 u['ss'+str(j)]='https://api.semanticscholar.org/graph/v1/paper/arXiv:'+k+'/citations?fields=title,externalIds,publicationDate&limit=80'
 u['oa'+str(j)]='https://api.openalex.org/works/https://doi.org/10.48550/arXiv.'+k
 u['oc'+str(j)]='https://api.opencitations.net/index/v2/citations/doi:10.48550/arXiv.'+k
 if j:u['art'+str(j)+'.pdf']='https://arxiv.org/pdf/'+k
u['cross']='https://api.crossref.org/works?query.title=Gyarfas-Sumner%20trees&rows=40'
u['xiv']='https://export.arxiv.org/api/query?search_query=all:%22Gy%C3%A1rf%C3%A1s-Sumner%22&max_results=80'
u['prob']='https://www.erdosproblems.com/738'
with cf.ThreadPoolExecutor(3) as p:list(p.map(get,u.items()))
