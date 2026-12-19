import os, requests, subprocess, concurrent.futures, json, sys
from pathlib import Path
from public_sources import fetch

def get(args):
 return fetch(args, root, retry=True)

root=Path(os.environ['T'])/'263';root.mkdir(exist_ok=True)
L={'src.pdf':'https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf','status':'https://www.erdosproblems.com/263','thread':'https://www.erdosproblems.com/forum/thread/263','eap':'https://www.erdosproblemaday.com/report/263','aix':'https://aixiv.online/problems/erdos-263','formal':'https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/263.lean','claim':'repos/1337isnot1337/solved-conjectures/issues/1377/comments?per_page=100','omega':'https://trureturing.org/research','ulam':'https://www.ulam.ai/research/erdos263.pdf'}
for i,q in enumerate(['"Erdos 263"','"Erdős 263"','"irrationality sequence"','"Erdős Problem 263"','"doubly exponential" "irrationality"']):
 q=requests.utils.quote(q)
 L['datacite'+str(i)]='https://api.datacite.org/dois?query='+q+'&page%5Bsize%5D=100'
 if i!=4:
  L['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+q+'&per_page=100'
  L['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+q
L['valency']='https://api.datacite.org/dois?query=prefix:10.83295%20AND%20irrationality&page%5Bsize%5D=100'
for repo in ['the-omega-institute/trureturing','google-deepmind/formal-conjectures','TheJustinSunPrize/awards','lefttosolve2/open-math-agents','1337isnot1337/solved-conjectures']:
 L[repo.split('/')[1]]='search/issues?per_page=100&q='+requests.utils.quote('repo:'+repo+' "263" OR "irrationality sequence" in:title,body,comments')
L['personal']='search/repositories?per_page=100&q='+requests.utils.quote('"erdos 263" OR "Erdős 263" OR "irrationality sequence"')
import re
audit=Path('research/erdos-263-dyadic/sources.md').read_text()
for a in set(re.findall(r"arxiv.org/(?:pdf|abs)/([0-9]{4}\.[0-9]{4,5})",audit)):
 L['abs'+a]='https://arxiv.org/abs/'+a
 L['ss'+a]='https://api.semanticscholar.org/graph/v1/paper/arXiv:'+a+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 L['oa'+a]='https://api.openalex.org/works/https://doi.org/10.48550/arXiv.'+a
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool: list(pool.map(get,L.items()))
for i in root.glob("oa*"):
 try:
  oa=json.loads(i.read_text())['id'].split('/')[-1]
  get(('cites'+i.name[2:],'https://api.openalex.org/works?per_page=200&filter=cites:'+oa))
 except:pass
