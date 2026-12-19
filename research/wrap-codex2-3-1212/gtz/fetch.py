import requests,os,concurrent.futures,urllib.parse,sys
def get(p):
 name,url=p
 try:
  r=requests.get(url,timeout=30);print(name,r.status_code,len(r.content),flush=True);open(name,'wb').write(r.content)
 except Exception as e:print(name,e,flush=True)
D={'holden.pdf':'https://raw.githubusercontent.com/sidneyholden1/OpenProblemsInNLA/codex/holden-ra18-complex-counterexample/references/holden-ra18-2026-09-13/manuscript/ra18.pdf','sun.pdf':'https://arxiv.org/pdf/2611.34506','seng.pdf':'https://arxiv.org/pdf/2604.05944','gtz.md':'https://raw.githubusercontent.com/GrigoryEvko/gtz/main/README.md','ra18.md':'https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/main/randomized-and-low-rank-approximation/RA-18/README.md','openai.md':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','ss.json':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.1016/S0024-3795(96)00301-1/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','oa.json':'https://api.openalex.org/works/https://doi.org/10.1016/s0024-3795(96)00301-1','wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','mathdb':'https://mathdb.com/p/414770/goreinov-tyrtyshnikov-zamarashkin-conjecture','omega':'https://trureturing.org/','mathdiscoveries':'https://mathdiscoveries.org/', 's2sun':'https://api.semanticscholar.org/graph/v1/paper/arXiv:2611.34506/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','s2sen':'https://api.semanticscholar.org/graph/v1/paper/arXiv:2604.05944/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'}
for i,t in enumerate(['Goreinov Tyrtyshnikov Zamarashkin','"GTZ conjecture"','"optimally bounded inverses"','creators.name:Zamarashkin','prefix:10.83295 AND submatrices']):
 q=urllib.parse.quote(t)
 D['datacite'+str(i)]='https://api.datacite.org/dois?query='+q+'&page%5Bsize%5D=100'
 if i<2:
  D['hexagon'+str(i)]='https://hexagonmath.org/api/v1/works?q='+q+'&per_page=100'
  D['palomar'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+q
with concurrent.futures.ThreadPoolExecutor(4) as e: list(e.map(get,D.items()))
