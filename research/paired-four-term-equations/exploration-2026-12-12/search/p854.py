import venues as v
from urllib.parse import urlencode
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import json,glob,re
v.f=Path('p854')
v.urls={k:v.urls[k].replace('75','854') for k in ['erdos','forum','ulam.pdf','aixiv','report','formal','teorth','disco','openai']}
v.urls.update({'primary.pdf':'https://users.renyi.hu/~p_erdos/1985-17.pdf','ss':'https://api.semanticscholar.org/graph/v1/paper/arXiv:2007.01808/citations?fields=title,abstract,year&limit=1000','oeis':'https://oeis.org/A389839/internal','history':'https://oeis.org/history?seq=A389839','max':'https://oeis.org/A048670','wiki':'https://erdosproblems.ai/wiki/problems/number_theory/E0854','author':'https://zenodo.org/records/24767144','arxiv':'https://export.arxiv.org/api/query?search_query=all%3A%22primorial%22&sortBy=submittedDate&max_results=60','ziller.pdf':'https://arxiv.org/pdf/2007.01808','brown.pdf':'https://arxiv.org/pdf/2311.06873','oa':'https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2007.01808','primes.pdf':'https://raw.githubusercontent.com/openai/math/main/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf','proofclaims':'https://www.erdosproblems.com/forum/thread/854/proof-claims'})
for p in glob.glob('ehs/*.tree'):
 t=json.load(open(p));a=[z['path'] for z in t['tree'] if re.search(r'(?:^|[/_ -])((erd[oő]s(problems)?|ep)[_ .-]?)?0*854([^0-9]|$)|A389839|A048670|primorial|jacobsthal',z['path'],re.I)];print(p,len(a),a[:5])
 if 'open-math-agents' in p:
  for j in a[:25]:v.urls[j.split('/')[-1]]='https://raw.githubusercontent.com/lefttosolve2/open-math-agents/HEAD/'+j
for j,q in enumerate(['"Erdős problem 854"','"A389839"','"primorial gaps"','"Erdos 854"','"Erdős 854"','"Jacobsthal" "gaps"','"primorial" "consecutive"','"primorial" "distinct"','prefix:10.83295 AND primorial','"Jacobsthal" "distinct differences"','"Ziller" "primorial"','"A048670"','"primorial"']):
 v.urls['dc'+str(j)]='https://api.datacite.org/dois?'+urlencode({'query':q,'page[size]':80})
 if j in [0,1,2,3,4,12]:
  v.urls['hx'+str(j)]='https://hexagonmath.org/api/v1/works?'+urlencode({'q':q.strip('"'),'per_page':50})
  v.urls['pm'+str(j)]='https://data.palomar-registry.org/api/v1/results?'+urlencode({'q':q.strip('"')})
  v.urls['oa'+str(j)]='https://api.openalex.org/works?'+urlencode({'filter':'title.search:'+q.strip('"'),'per_page':40})
(v.f/'sources.json').write_text(json.dumps(v.urls,indent=2))
with ThreadPoolExecutor(6) as ex:list(ex.map(v.get,list(v.urls)))
if (v.f/'oa').exists():
 a=json.load(open(v.f/'oa'));print(a['title'],a['id'],a['cited_by_count']);v.urls['cited']='https://api.openalex.org/works?filter=cites:'+a['id'].split('/')[-1]+'&per_page=200';v.get('cited')
