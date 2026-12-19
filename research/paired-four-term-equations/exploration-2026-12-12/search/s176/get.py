from urllib.parse import urlencode as enc,quote
import venues as v
from pathlib import Path
import json,re,subprocess,sys
from concurrent.futures import ThreadPoolExecutor
v.f=Path("s176")
w=json.load(open('p176/sources.json'))
v.urls={k:q for k,q in w.items() if not k.startswith(('pm','oa','hx','dc','Erdos','erdos-176'))and k not in ('ziller.pdf','arxiv','ss')}
v.urls.update({"orig79.pdf":"https://users.renyi.hu/~p_erdos/1979-07.pdf","omega":"https://trureturing.org/research","zbl":"https://zbmath.org/?q=ti%3A%22van+der+Waerden+numbers%22","pd.pdf":"https://arxiv.org/pdf/2611.41715v2","gcl":"https://grandchallenge.ai/MATH-PROGRAMME/erdos/problems/0176/","arxiv":"https://export.arxiv.org/api/query?"+enc({"search_query":'all:"van der Waerden"','sortBy':'submittedDate','sortOrder':'descending','max_results':45}),"ss":"https://api.semanticscholar.org/graph/v1/paper/search?"+enc({"query":"lower bounds for van der Waerden numbers 2026","fields":"title,externalIds,citationCount","limit":30}),"cross":"https://api.crossref.org/works?"+enc({"query.bibliographic":"van der Waerden numbers lower bounds almost monochromatic progressions 2026","rows":25}),"bloom138":"https://www.erdosproblems.com/138","bloom187":"https://www.erdosproblems.com/187","forum138":"https://www.erdosproblems.com/forum/thread/138","gkit":"https://github.com/KitaKen1/erdos176-nksqrtk-polynomial-bound-lean","ow":"https://api.openalex.org/works?"+enc({'search':'A survey of problems in combinatorial number theory Erdős 1980','per_page':5})})
qs=['"Erdős 176"','"Erdos 176"','"arithmetic progressions" "discrepancy"','"almost monochromatic" "arithmetic progressions"','"superexponential" "van der Waerden"','"van der Waerden numbers"','"Erdos problem 176"','"proportional discrepancy"','"Cohen" "progressions" "coloring"','"A398541"','"paired scales" "progressions"','"fixed fraction" "progressions"','"arithmetic progression discrepancy"','"van der Waerden" "lower bound"','prefix:10.83295 AND Waerden']
for r,q in enumerate(qs):
 v.urls['dc'+str(r)]='https://api.datacite.org/dois?'+enc({'query':q,'page[size]':100})
 if r in (0,1,4,5,6,7,9,12):
  v.urls['hx'+str(r)]='https://hexagonmath.org/api/v1/works?'+enc({'q':q.strip('"'),'per_page':50})
  v.urls['pm'+str(r)]='https://data.palomar-registry.org/api/v1/results?'+enc({'q':q.strip('"')})
  v.urls['oa'+str(r)]='https://api.openalex.org/works?'+enc({'filter':'title.search:'+q.strip('"'),'per_page':50})
(v.f/'sources.json').write_text(json.dumps(v.urls,indent=1))
with ThreadPoolExecutor(5) as ex:list(ex.map(v.get,list(v.urls)))
