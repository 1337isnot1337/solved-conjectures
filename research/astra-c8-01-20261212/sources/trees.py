import requests,concurrent.futures,pathlib,pymupdf,json,re
from bs4 import BeautifulSoup
P=pathlib.Path
U={'final':'https://people.math.ethz.ch/~sudakovb/covering-by-monochromatic-trees.pdf','bradac':'https://arxiv.org/pdf/2109.02569','arxbks':'https://arxiv.org/abs/1902.05055','author':'https://www.math.ias.edu/~matija.bucic/','author2':'https://people.math.ethz.ch/~sudakovb/papers.html','author3':'https://people.maths.ox.ac.uk/korandi/','graph':'https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i4p37/pdf/','wiki':'https://erdosproblems.ai/wiki/library/set_systems/bucic_et_al_2021_covering_graphs_by_monochromatic_trees_and_helly_type_results_for_hypergraphs'}
for tag,doi in [('bks','10.1007/s00493-020-4292-9'),('brad','10.1002/rsa.21120'),('arx','10.48550/arXiv.1902.05055')]:
 for key,template in [('s2','https://api.semanticscholar.org/graph/v1/paper/DOI:{}/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'), ('oa','https://api.openalex.org/works/https://doi.org/{}'),('oc','https://api.opencitations.net/index/v2/citations/doi:{}'),('cr','https://api.crossref.org/works/{}')]:U[key+tag]=template.format(doi)
def one(v):
 name,url=v
 try:
  path=P(name)
  if path.exists() and path.stat().st_size>1000:return
  r=requests.get(url,timeout=35)
  path.write_bytes(r.content); print(name,r.status_code,len(r.content),flush=True)
  if r.content.startswith(b'%PDF'):path.with_suffix('.txt').write_text('\n'.join(w.get_text() for w in pymupdf.open(path,filetype='pdf')))
  if 'html' in r.headers.get('Content-Type',''):path.with_suffix('.txt').write_text(BeautifulSoup(r.content,'html.parser').get_text(' ',strip=True))
  if name.startswith('oa') and r.ok:one(('cites'+name,'https://api.openalex.org/works?filter=cites:'+r.json()['id'].split('/')[-1]+'&per_page=200'))
 except Exception as e:print(name,str(e)[:85])
with concurrent.futures.ThreadPoolExecutor(3) as pool:list(pool.map(one,U.items()))
