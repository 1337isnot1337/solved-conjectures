import venues as v
from urllib.parse import urlencode
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import json,glob,re
v.f=Path('unit168')
v.urls={k:v.urls[k].replace('75','168') for k in ['erdos','forum','ulam.pdf','aixiv','report','formal']}
v.urls.update({'oa':'https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2612.11149','ss':'https://api.semanticscholar.org/graph/v1/paper/arXiv:2612.11149/citations?fields=title,abstract,year&limit=1000','oeis':'https://oeis.org/A386439/internal','history':'https://oeis.org/history?seq=A386439','wiki':'https://erdosproblems.ai/wiki/problems/additive_combinatorics/E0168','author':'https://raw.githubusercontent.com/daizisheng/erdos-168/HEAD/README.md','arxiv':'https://export.arxiv.org/api/query?search_query=all%3A%22Erdos+Problem+168%22&max_results=40','lly.pdf':'https://arxiv.org/pdf/2612.11149','lly':'https://arxiv.org/abs/2612.11149','proofclaims':'https://www.erdosproblems.com/forum/thread/168/proof-claims','gen':'https://raw.githubusercontent.com/rjwalters/lean-genius/HEAD/proofs/Proofs/Erdos168Problem.lean','ssgsw':'https://api.semanticscholar.org/graph/v1/paper/search?query=On%20extremal%20density%20theorems%20for%20linear%20forms&fields=title,externalIds,citationCount&limit=3','oagsw':'https://api.openalex.org/works?filter=title.search:On%20extremal%20density%20theorems%20for%20linear%20forms&per_page=5'})
for p in glob.glob('ehs/*.tree'):
 t=json.load(open(p));a=[z['path'] for z in t['tree'] if re.search(r'(?:^|[/_ -])((erd[oő]s(problems)?|ep)[_ .-]?)?0*168([^0-9]|$)|A386439|2612.11149',z['path'],re.I)];print(p,len(a),a[:5])
 if 'open-math-agents' in p:
  for j in a[:15]:v.urls[j.split('/')[-1]]='https://raw.githubusercontent.com/lefttosolve2/open-math-agents/HEAD/'+j
for j,q in enumerate(['"Erdős problem 168"','"A386439"','"2612.11149"','"Erdos 168"','"Erdős 168"','"Graham" "Witsenhausen" "density"','"2n,3n" "irrationality"','"3-smooth" "density"','prefix:10.83295 AND irrationality','creators.name:Witsenhausen AND extremal','"extremal density theorems for linear forms"']):
 v.urls['dc'+str(j)]='https://api.datacite.org/dois?'+urlencode({'query':q,'page[size]':50})
 if j in [0,1,2,3,4]:
  v.urls['hx'+str(j)]='https://hexagonmath.org/api/v1/works?'+urlencode({'q':q.strip('"'),'per_page':100})
  v.urls['pm'+str(j)]='https://data.palomar-registry.org/api/v1/results?'+urlencode({'q':q.strip('"')})
(v.f/'sources.json').write_text(json.dumps(v.urls,indent=2))
with ThreadPoolExecutor(5) as ex:list(ex.map(v.get,list(v.urls)))
for k in ['oa','oagsw']:
 if (v.f/k).exists():
  a=json.load(open(v.f/k));a=a.get('results',[a])
  for p in a[:1]:
   print(p['title'],p['id'],p.get('doi'),p['cited_by_count'])
   v.urls[k+'cites']='https://api.openalex.org/works?filter=cites:'+p['id'].split('/')[-1]+'&per_page=200'
   v.get(k+'cites')
