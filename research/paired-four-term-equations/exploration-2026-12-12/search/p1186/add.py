import venues as v
from urllib.parse import urlencode as u
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import json,glob,re
v.f=Path('p1186')
v.urls={'cs.pdf':'https://arxiv.org/pdf/1212.3681','gt.pdf':'https://arxiv.org/pdf/1002.2028','alt.pdf':'https://arxiv.org/pdf/2209.14083','pr.pdf':'https://arxiv.org/pdf/math/0609532','gcl':'https://grandchallenge.ai/MATH-PROGRAMME/erdos/problems/1186/','primary':'https://api.crossref.org/works/10.1016/S0167-5060(08)70697-6','ss0':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.1016/S0167-5060(08)70697-6/citations?fields=title,abstract,year&limit=1000','ss1':'https://api.semanticscholar.org/graph/v1/paper/arXiv:1212.3681/citations?fields=title,abstract,year&limit=1000','ss2':'https://api.semanticscholar.org/graph/v1/paper/arXiv:math/0609532/citations?fields=title,abstract,year&limit=1000','oa0a':'https://api.openalex.org/works/https://doi.org/10.1016/S0167-5060(08)70697-6','oa1a':'https://api.openalex.org/works/https://doi.org/10.1137/130935677','omfiles':'https://api.github.com/repos/lefttosolve2/open-math-agents/pulls/265373/files','ct':'https://api.github.com/repos/incrediblecrab/erdos-1186','site':'https://www.erdosproblems.com/latex/1186'}
for r in ['dreadpiratechan/erdos-1186','incrediblecrab/armchair-mathematics','incrediblecrab/erdos-1186','pandakingpunc/erdos-1186-search','bckiral/delta3-erdos1186','carlostoledo1891/delta3-hol4','koolkao/left-to-solve-proofs','VictorLiwentao/fc-palomar-proofs']:
 v.urls[r.split('/')[0]]='https://raw.githubusercontent.com/'+r+'/main/README.md'
for j,q in enumerate(['monochromatic arithmetic progressions','limiting counts of arithmetic progressions interval convergence','Ramsey multiplicity of arithmetic progressions','minimum k term arithmetic progressions']):
 v.urls['cross'+str(j)]='https://api.crossref.org/works?'+u({'query.title':q,'rows':45})
 v.urls['arx'+str(j)]='https://export.arxiv.org/api/query?'+u({'search_query':'all:"arithmetic progressions" AND (all:"monochromatic" OR all:"convergence")','sortBy':'submittedDate','sortOrder':'descending','max_results':90}) if j==0 else 'https://export.arxiv.org/api/query?'+u({'search_query':'all:"'+q+'"','sortBy':'submittedDate','sortOrder':'descending','max_results':35})
(v.f/'more.json').write_text(json.dumps(v.urls,indent=1))
with ThreadPoolExecutor(4) as ex:list(ex.map(v.get,list(v.urls)))
for j in ['oa0a','oa1a']:
 if (v.f/j).exists():
  a=json.load(open(v.f/j));print(a['title'],a['id'],a['cited_by_count']);v.urls[j+'cited']='https://api.openalex.org/works?filter=cites:'+a['id'].split('/')[-1]+'&per_page=200';v.get(j+'cited')
