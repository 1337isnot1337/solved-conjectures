import os, requests, subprocess, concurrent.futures, json, sys
from pathlib import Path
from public_sources import fetch

def get(args):
 return fetch(args, root, retry=True)

root=Path(os.environ['T'])/'41';root.mkdir(exist_ok=True)
L={'src.pdf':'https://users.renyi.hu/~p_erdos/1980-03.pdf','status':'https://www.erdosproblems.com/41','thread':'https://www.erdosproblems.com/forum/thread/41','eap':'https://www.erdosproblemaday.com/report/41','aix':'https://aixiv.online/problems/erdos-41','formal':'https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/41.lean','claim':'repos/1337isnot1337/solved-conjectures/issues/1396/comments?per_page=100','omega':'https://trureturing.org/research','ulam':'https://www.ulam.ai/research/erdos41.pdf'}
for i,q in enumerate(['"Erdos 41"','"Erdős 41"','"B3 sequence"','"Erdős Problem 41"','"infinite Sidon" "liminf"']):
 q=requests.utils.quote(q)
 L['datacite'+str(i)]='https://api.datacite.org/dois?query='+q+'&page%5Bsize%5D=100'
 if i!=4:
  L['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+q+'&per_page=100'
  L['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+q
L['valency']='https://api.datacite.org/dois?query=prefix:10.83295%20AND%20liminf&page%5Bsize%5D=100'
for repo in ['the-omega-institute/trureturing','google-deepmind/formal-conjectures','TheJustinSunPrize/awards','lefttosolve2/open-math-agents','1337isnot1337/solved-conjectures']:
 L[repo.split('/')[1]]='search/issues?per_page=100&q='+requests.utils.quote('repo:'+repo+' "Erdos 41" OR "B3 sequence" in:title,body,comments')
L['personal']='search/repositories?per_page=100&q='+requests.utils.quote('"erdos 41" OR "Erdős 41" OR "B3 sequence"')
import re
L.update({"openai":"https://raw.githubusercontent.com/openai/math/main/CONTENTS.md","wiki":"https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics","mathdisc":"https://mathdiscoveries.org","deepsrc":"https://www.erdosproblems.com/41?disclaimer=1"})
audit=Path('research/erdos-41-infinite-b3/SOURCES.md').read_text()
for a in {"2607.23795","2611.01871"}|set(re.findall(r"arxiv.org/(?:pdf|abs)/([0-9]{4}\.[0-9]{4,5})",audit)):
 L['abs'+a]='https://arxiv.org/abs/'+a
 L['ss'+a]='https://api.semanticscholar.org/graph/v1/paper/arXiv:'+a+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 L['oa'+a]='https://api.openalex.org/works/https://doi.org/10.48550/arXiv.'+a
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool: list(pool.map(get,L.items()))
for i in root.glob("oa*"):
 try:
  oa=json.loads(i.read_text())['id'].split('/')[-1]
  get(('cites'+i.name[2:],'https://api.openalex.org/works?per_page=200&filter=cites:'+oa))
 except:pass
