import venues as v
from urllib.parse import urlencode
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import json
v.f=Path('eht')
v.urls={k:v.urls[k].replace('75','616') for k in ['erdos','forum','ulam.pdf','aixiv','report','formal']}
doi='10.1016/0097-3165(91)90074-Q'
v.urls.update({'oa':'https://api.openalex.org/works/https://doi.org/'+doi,'ss':'https://api.semanticscholar.org/graph/v1/paper/DOI:'+doi+'/citations?fields=title,abstract,year&limit=1000','cross':'https://api.crossref.org/works/'+doi,'opencit':'https://api.opencitations.net/index/v2/citations/doi:'+doi,'wiki':'https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0616','biblio':'https://www.maths.tcd.ie/EMIS/classics/Erdos/1991.htm','reconstruction.pdf':'https://api.scinet.pub/f/e18b081e-6e0d-4664-a08e-3f2013f0897a','author':'https://users.renyi.hu/~tuza/','arxiv':'https://export.arxiv.org/api/query?search_query=all%3A%22local+constraints+ensuring+small+representing+sets%22&max_results=40','lees':'https://api.github.com/repos/LeeMarshall1113/ai-math-results/releases?per_page=100'})
for j,q in enumerate(['"Erdős problem 616"','"local constraints ensuring small representing sets"','"local transversal"','"Erdos 616"','"Erdős 616"','"Hajnal" "Tuza" "representing"','"3r-3" "transversal"','"Hajnal" "Tuza" "transversal"','prefix:10.83295 AND transversal','creators.name:Tuza AND representing']):
 v.urls['dc'+str(j)]='https://api.datacite.org/dois?'+urlencode({'query':q,'page[size]':50})
 if j in [0,2,3,4]:
  v.urls['hx'+str(j)]='https://hexagonmath.org/api/v1/works?'+urlencode({'q':q.strip('"'),'per_page':100})
  v.urls['pm'+str(j)]='https://data.palomar-registry.org/api/v1/results?'+urlencode({'q':q.strip('"')})
(v.f/'sources.json').write_text(json.dumps(v.urls,indent=2))
with ThreadPoolExecutor(5) as ex:list(ex.map(v.get,list(v.urls)))
if (v.f/'oa').exists():
 v.urls['oacites']='https://api.openalex.org/works?filter=cites:'+json.load(open(v.f/'oa'))['id'].split('/')[-1]+'&per_page=200'
 v.get('oacites')
