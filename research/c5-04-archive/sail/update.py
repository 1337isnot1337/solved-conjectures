from urllib.parse import quote
import requests,concurrent.futures as cf,pathlib
d='10.37236/1293'
q='"monochromatic sail"'
u={'dc':'https://api.datacite.org/dois?query='+quote(q)+'&page%5Bsize%5D=100','dc2':'https://api.datacite.org/dois?query='+quote('Steiner "sail"')+'&page%5Bsize%5D=100','ss':'https://api.semanticscholar.org/graph/v1/paper/DOI:'+d+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','oa':'https://api.openalex.org/works/https://doi.org/'+d,'hex':'https://hexagonmath.org/api/v1/works?q=monochromatic%20sail&per_page=100','pal':'https://data.palomar-registry.org/api/v1/results?q=monochromatic%20sail','ope':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','arxiv':'https://export.arxiv.org/api/query?search_query=all:%22monochromatic%20sail%22&max_results=50','cr':'https://api.crossref.org/works?query.bibliographic=monochromatic%20sail%20Gyarfas&rows=15','w':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','md':'https://mathdiscoveries.org/','aix':'https://aixiv.online/','ep':'https://www.erdosproblems.com/search?q=nearly+bipartite','ed':'https://erdosproblemaday.com','t':'https://trureturing.org/research','gn':'https://conjectures.io/'}
u.update({"gran":"https://users.renyi.hu/~gyarfas/Cikkek/182_jcd1.pdf","sark":"https://real.mtak.hu/162638/1/98.pdf"})
for v in ["ss","oa","w"]: del u[v]
def get(a):
 k,url=a
 try:
  r=requests.get(url,timeout=14);print(k,r.status_code,len(r.content),flush=True);pathlib.Path(k+'.raw').write_bytes(r.content)
  if k=='oa' and r.ok:get(('oac','https://api.openalex.org/works?filter=cites:'+r.json()['id'].split('/')[-1]+'&per_page=200'))
 except Exception as e:print(k,str(e)[:110])
if __name__=="__main__":
 with cf.ThreadPoolExecutor(4) as pool:list(pool.map(get,u.items()))
