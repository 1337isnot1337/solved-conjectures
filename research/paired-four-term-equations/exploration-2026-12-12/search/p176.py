import venues as v
from urllib.parse import urlencode
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import json,glob,re
v.f=Path('p176')
v.urls={k:v.urls[k].replace('75','176') for k in ['erdos','forum','ulam.pdf','aixiv','report','formal','teorth','disco','openai']}
v.urls.update({'cohen':'https://api.github.com/repos/1337isnot1337/solved-conjectures/issues/1404','new':'https://api.github.com/repos/rohanarun/van-der-waerden-refinement/commits','kit':'https://raw.githubusercontent.com/KitaKen1/erdos176-nksqrtk-polynomial-bound-lean/HEAD/README.md','bito':'https://raw.githubusercontent.com/AItoBit/erdos176-palomar/HEAD/README.md','primary.pdf':'https://users.renyi.hu/~p_erdos/1980-03.pdf','ss':'https://api.semanticscholar.org/graph/v1/paper/arXiv:2608.20824/citations?fields=title,abstract,year&limit=1000','oeis':'https://oeis.org/A398541/internal','history':'https://oeis.org/history?seq=A398541','max':'https://oeis.org/A005346','wiki':'https://erdosproblems.ai/wiki/problems/discrepancy/E0176','author':'https://raw.githubusercontent.com/rohanarun/van-der-waerden-refinement/42f4c8a9b7b372f12b67318ef7300c34db6b8d55/digit-rank-proof.md','arxiv':'https://export.arxiv.org/api/query?search_query=all%3A%22primorial%22&sortBy=submittedDate&max_results=60','ziller.pdf':'https://arxiv.org/pdf/2608.20824','brown.pdf':'https://arxiv.org/pdf/2611.22205','oa':'https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2608.20824','primes.pdf':'https://raw.githubusercontent.com/openai/math/main/preprints/Quantitative-Superexponential-Bounds-for-van-der-Waerden-Numbers-September-23-2026/paper.pdf','proofclaims':'https://www.erdosproblems.com/forum/thread/176/proof-claims'})
for p in glob.glob('ehs/*.tree'):
 t=json.load(open(p));a=[z['path'] for z in t['tree'] if re.search(r'(?:^|[/_ -])((erd[oő]s(problems)?|ep)[_ .-]?)?0*176([^0-9]|$)|A398541|A005346|VanDerWaerden|van-der-waerden|arithmeticprogressiondiscrepancy',z['path'],re.I)];print(p,len(a),a[:5])
 if 'open-math-agents' in p:
  for j in a[:25]:v.urls[j.split('/')[-1]]='https://raw.githubusercontent.com/lefttosolve2/open-math-agents/HEAD/'+j
for j,q in enumerate(['"Erdős problem 176"','"A398541"','"progression discrepancy"','"Erdos 176"','"Erdős 176"','"almost monochromatic" "progression"','"van der Waerden" "lower bound"','"discrepancy" "arithmetic progression"','prefix:10.83295 AND discrepancy','"fixed minority" "progressions"','"superexponential" "Waerden"','"A005346"','"van der Waerden"']):
 v.urls['dc'+str(j)]='https://api.datacite.org/dois?'+urlencode({'query':q,'page[size]':80})
 if j in [0,1,2,3,4,12]:
  v.urls['hx'+str(j)]='https://hexagonmath.org/api/v1/works?'+urlencode({'q':q.strip('"'),'per_page':50})
  v.urls['pm'+str(j)]='https://data.palomar-registry.org/api/v1/results?'+urlencode({'q':q.strip('"')})
  v.urls['oa'+str(j)]='https://api.openalex.org/works?'+urlencode({'filter':'title.search:'+q.strip('"'),'per_page':40})
(v.f/'sources.json').write_text(json.dumps(v.urls,indent=2))
with ThreadPoolExecutor(6) as ex:list(ex.map(v.get,list(v.urls)))
if (v.f/'oa').exists():
 a=json.load(open(v.f/'oa'));print(a['title'],a['id'],a['cited_by_count']);v.urls['cited']='https://api.openalex.org/works?filter=cites:'+a['id'].split('/')[-1]+'&per_page=200';v.get('cited')
