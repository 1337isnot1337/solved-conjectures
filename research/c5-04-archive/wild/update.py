from urllib.parse import quote
import requests,concurrent.futures as cf,pathlib
d='10.37236/1293'
q='"wild number"'
u={'dc':'https://api.datacite.org/dois?query='+quote(q)+'&page%5Bsize%5D=100','dc2':'https://api.datacite.org/dois?query='+quote('Dawkins "wild"')+'&page%5Bsize%5D=100','ss':'https://api.semanticscholar.org/graph/v1/paper/DOI:'+d+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','oa':'https://api.openalex.org/works/https://doi.org/'+d,'hex':'https://hexagonmath.org/api/v1/works?q=wild%20number&per_page=100','pal':'https://data.palomar-registry.org/api/v1/results?q=wild%20number','ope':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','arxiv':'https://export.arxiv.org/api/query?search_query=all:%22wild%20number%22&max_results=50','cr':'https://api.crossref.org/works?query.bibliographic=wild%20number%20Gyarfas&rows=15','w':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','md':'https://mathdiscoveries.org/','aix':'https://aixiv.online/','ep':'https://www.erdosproblems.com/search?q=nearly+bipartite','ed':'https://erdosproblemaday.com','t':'https://trureturing.org/research','gn':'https://conjectures.io/'}
u.update({"dn":"https://arxiv.org/pdf/2610.22142","abs":"https://arxiv.org/abs/2610.22142","old":"https://arxiv.org/abs/2508.06711","noel":"https://raw.githubusercontent.com/NOELOO6/wild-number/HEAD/README.md","noelgit":"https://api.github.com/repos/NOELOO6/wild-number/commits?per_page=10","aftd":"https://rainwangphy.github.io/aftd-platform/blog/2026-10-28-op-306-2/","others":"https://api.github.com/repos/rainwangphy/aftd-platform/git/trees/HEAD?recursive=1","ssnew":"https://api.semanticscholar.org/graph/v1/paper/arXiv:2610.22142/citations?fields=title,abstract,publicationDate&limit=1000","oaold":"https://api.openalex.org/works/https://doi.org/10.48550/arxiv.2610.22142"})
for v in ["ss","oa","w"]: del u[v]
def get(a):
 k,url=a
 try:
  r=requests.get(url,timeout=14);print(k,r.status_code,len(r.content),flush=True);pathlib.Path(k+'.raw').write_bytes(r.content)
  if k=='oa' and r.ok:get(('oac','https://api.openalex.org/works?filter=cites:'+r.json()['id'].split('/')[-1]+'&per_page=200'))
 except Exception as e:print(k,str(e)[:110])
if __name__=="__main__":
 with cf.ThreadPoolExecutor(4) as pool:list(pool.map(get,u.items()))
