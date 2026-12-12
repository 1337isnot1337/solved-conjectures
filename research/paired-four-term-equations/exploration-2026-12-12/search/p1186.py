import venues as v
from urllib.parse import urlencode
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import json,glob,re
v.f=Path('p1186')
v.urls={k:v.urls[k].replace('75','1186') for k in ['erdos','forum','ulam.pdf','aixiv','report','formal','teorth','disco','openai','omega','wiki']}
v.urls.update({'author':'https://users.renyi.hu/~p_erdos/','crab':'https://raw.githubusercontent.com/incrediblecrab/erdos-1186/HEAD/README.md','notes':'https://raw.githubusercontent.com/incrediblecrab/erdos-1186/HEAD/NOTES.md','ss':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.1016/S0167-5060(08)70173-6/citations?fields=title,abstract,year&limit=1000','ai':'https://erdosproblems.ai/problems/1186','arxiv':'https://export.arxiv.org/api/query?search_query=all%3A%22monochromatic%22+AND+all%3A%22progressions%22&sortBy=submittedDate&max_results=60','t.pdf':'https://arxiv.org/pdf/2612.00335','proofclaims':'https://www.erdosproblems.com/forum/thread/1186/proof-claims','oa':'https://api.openalex.org/works?filter=title.search:a%20survey%20of%20problems%20in%20combinatorial%20number%20theory&per_page=10'})
for p in glob.glob('ehs/*.tree'):
 t=json.load(open(p));a=[z['path'] for z in t['tree'] if re.search(r'(?:^|[/_ -])((erd[oő]s(problems)?|ep)[_ .-]?)?0*1186([^0-9]|$)|monochrom.*progr|RamseyMultiplic|VanDerWaerden|van-der-waerden',z['path'],re.I)];print(p,len(a),a[:5])
 if 'open-math-agents' in p:
  for j in a[:25]:v.urls[j.split('/')[-1]]='https://raw.githubusercontent.com/lefttosolve2/open-math-agents/HEAD/'+j
for j,q in enumerate(['"Erdős problem 1186"','"monochromatic progressions"','"monochromatic arithmetic progressions"','"Erdos 1186"','"Erdős 1186"','"Ramsey multiplicity" "progression"','"van der Waerden" "lower bound"','"monochromatic" "k-term"','prefix:10.83295 AND monochromatic','"minimum number" "progressions"','"superexponential" "Waerden"','"Parrilo" "Saracino"','"monochromatic" "multiplicity"','creators.name:Saracino','creators.name:Toledo AND monochromatic']):
 v.urls['dc'+str(j)]='https://api.datacite.org/dois?'+urlencode({'query':q,'page[size]':90})
 if j in [0,1,2,3,4,12]:
  v.urls['hx'+str(j)]='https://hexagonmath.org/api/v1/works?'+urlencode({'q':q.strip('"'),'per_page':70})
  v.urls['pm'+str(j)]='https://data.palomar-registry.org/api/v1/results?'+urlencode({'q':q.strip('"')})
  v.urls['oa'+str(j)]='https://api.openalex.org/works?'+urlencode({'filter':'title.search:'+q.strip('"'),'per_page':70})
(v.f/'sources.json').write_text(json.dumps(v.urls,indent=2))
with ThreadPoolExecutor(5) as ex:list(ex.map(v.get,list(v.urls)))
