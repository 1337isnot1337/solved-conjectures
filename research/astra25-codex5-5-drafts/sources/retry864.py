import os, requests, subprocess, concurrent.futures, json, sys
from pathlib import Path
from public_sources import fetch

def get(args):
 return fetch(args, root, retry=True)

root=Path(os.environ['T'])/'864';root.mkdir(exist_ok=True)
L={'src.pdf':'https://hrj.episciences.org/125/pdf','paper':'https://doi.org/10.46298/hrj.1992.125','status':'https://www.erdosproblems.com/864','thread':'https://www.erdosproblems.com/forum/thread/864','eap':'https://www.erdosproblemaday.com/report/864','aix':'https://aixiv.online/problems/erdos-864','formal':'https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/864.lean','wiki':'https://erdosproblems.ai/wiki/problems/additive_bases/E0864','claim':'repos/1337isnot1337/solved-conjectures/issues/1120/comments?per_page=100','omega':'https://trureturing.org/research'}
for j,doi in enumerate(['10.46298/hrj.1992.125','10.1016/0022-314X(91)90083-N']):
 L['ss'+str(j)]='https://api.semanticscholar.org/graph/v1/paper/DOI:'+doi+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 L['oa'+str(j)]='https://api.openalex.org/works/https://doi.org/'+doi
for j,q in enumerate(['"Erdos 864"','"Erdős 864"','"repeated sum"','"almost Sidon"','"Erdős Problem 864"','"one exception" Sidon']):
 q=requests.utils.quote(q)
 L['datacite'+str(j)]='https://api.datacite.org/dois?query='+q+'&page%5Bsize%5D=100'
 if j!=5:
  L['hex'+str(j)]='https://hexagonmath.org/api/v1/works?q='+q+'&per_page=100'
  L['pal'+str(j)]='https://data.palomar-registry.org/api/v1/results?q='+q
L['valency']='https://api.datacite.org/dois?query=prefix:10.83295%20AND%20Sidon&page%5Bsize%5D=100'
for repo in ['the-omega-institute/trureturing','google-deepmind/formal-conjectures','TheJustinSunPrize/awards','lefttosolve2/open-math-agents','1337isnot1337/solved-conjectures']:
 L[repo.split('/')[1]]='search/issues?per_page=100&q='+requests.utils.quote('repo:'+repo+' "864" OR "repeated sum" OR "Erdős–Freud" in:title,body,comments')
L['personal']='search/repositories?per_page=100&q='+requests.utils.quote('"erdos 864" OR "Erdős 864" OR "Sidon repeated sum"')
L["kawane"]="https://api.datacite.org/dois/10.5281/zenodo.25070126"
L["kawane2"]="https://zenodo.org/api/records/25070126"
L["forum"]="https://github.com/teorth/erdosproblems/issues/143"
L["ulam"]="https://www.ulam.ai/research/erdos864.pdf"
L["coord"]="repos/1337isnot1337/solved-conjectures/issues/156/comments?per_page=100&sort=created&direction=desc"
L["updated"]="repos/1337isnot1337/solved-conjectures/issues/1120/comments?per_page=100"
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool: list(pool.map(get,L.items()))
for j in '01':
 try:
  oa=json.loads((root/('oa'+j)).read_text())['id'].split('/')[-1]
  get(('cites'+j,'https://api.openalex.org/works?per_page=200&filter=cites:'+oa))
 except:pass
