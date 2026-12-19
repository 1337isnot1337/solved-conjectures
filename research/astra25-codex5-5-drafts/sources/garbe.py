import os, requests, subprocess, concurrent.futures, json, sys
from pathlib import Path
from public_sources import fetch

def get(args):
 return fetch(args, root, retry=False)

root=Path(os.environ['T'])/'garbe';root.mkdir(exist_ok=True)
L={'src.pdf':'https://arxiv.org/pdf/2611.26037','ar':'https://arxiv.org/abs/2611.26037','ss':'https://api.semanticscholar.org/graph/v1/paper/arXiv:2611.26037/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','oa':'https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2611.26037','author':'https://www.frederikgarbe.com/','thread':'repos/1337isnot1337/solved-conjectures/issues/1499/comments?per_page=100','mathcharts':'https://erdosproblems.com/search?q=Moore+bound','formal':'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/README.md','aix':'https://aixiv.online/search?q=Moore%20bound','epaday':'https://erdosproblemaday.com/search?q=Moore%20bound'}
for j,q in enumerate(['"Moore bound"','"2611.26037"','"diameter three" defect','"Garbe" "girths"']):
 q=requests.utils.quote(q)
 L['datacite'+str(j)]='https://api.datacite.org/dois?query='+q+'&page%5Bsize%5D=100'
 if j!=3:
  L['hex'+str(j)]='https://hexagonmath.org/api/v1/works?q='+q+'&per_page=100'
  L['pal'+str(j)]='https://data.palomar-registry.org/api/v1/results?q='+q
L['valency']='https://api.datacite.org/dois?query=prefix:10.83295%20AND%20Moore&page%5Bsize%5D=100'
for repo in ['the-omega-institute/trureturing','google-deepmind/formal-conjectures','TheJustinSunPrize/awards','lefttosolve2/open-math-agents','1337isnot1337/solved-conjectures']:
 L[repo.split('/')[1]]='search/issues?per_page=100&q='+requests.utils.quote('repo:'+repo+' "Moore bound" OR "2611.26037" OR "linear defect" in:title,body,comments')
L['personal']='search/repositories?per_page=100&q='+requests.utils.quote('"Moore bound" OR "2611.26037" OR "Garbe diameter"')
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool: list(pool.map(get,L.items()))
try:
 oa=json.loads((root/'oa').read_text())['id'].split('/')[-1]
 get(('cites','https://api.openalex.org/works?filter=cites:'+oa))
except:pass
