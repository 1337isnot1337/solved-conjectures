import os, requests, subprocess, concurrent.futures, json, sys
from pathlib import Path
from public_sources import fetch

def get(args):
 return fetch(args, root, retry=True)

target=sys.argv[1]
if target not in ('158',): raise ValueError("Unknown search")
root=Path(os.environ['T'])/target
root.mkdir(exist_ok=True)
L={'wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','omega':'https://trureturing.org/research'}
if target=='158':
 qs=['"Erdős" "158" "Sidon"','"infinite" "generalized Sidon"','"sum sets of Sidon"','"generalized Sidon"','"Sidon sequences" "liminf"']
 word='Sidon';ghphrase='"Erdos158" OR "Erdos 158" "Sidon" OR "generalized Sidon" OR "infinite Sidon"';nr=1136
 L.update({'primary.pdf':'https://real.mtak.hu/110604/1/1-s2.0-S0022314X84710407-main.pdf','aix':'https://aixiv.online/problems/erdos-158','eap':'https://www.erdosproblemaday.com/report/158','cross':'https://api.crossref.org/works?query.bibliographic=Erdos+On+sum+sets+of+Sidon+sets+Sarkozy+Sos+1994','formal':'https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/158.lean','openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','mathdisc':'https://mathdiscoveries.org','pris':'https://www.erdosproblems.com/158','social':'https://www.erdosproblems.com/forum/thread/158','claims':'https://www.erdosproblems.com/forum/thread/158/proof-claims','ob.pdf':'https://arxiv.org/pdf/2607.23795v2','ob':'https://www.math.csi.cuny.edu/~obryant/','primaryauthor':'https://users.renyi.hu/~p_erdos/'})
 refs=['2607.23795','2605.30922','2607.11351']
 dois=['10.1006/jnth.1994.1040','10.1016/S0022-314X(84)71040-7']
L['claim']='repos/1337isnot1337/solved-conjectures/issues/'+str(nr)+'/comments?per_page=100'
for i,q in enumerate(qs):
 q=requests.utils.quote(q)
 L['datacite'+str(i)]='https://api.datacite.org/dois?query='+q+'&page%5Bsize%5D=100'
 if i!=4:
  L['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+q+'&per_page=100'
  L['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+q
L['valency']='https://api.datacite.org/dois?query=prefix:10.83295%20AND%20'+word+'&page%5Bsize%5D=100'
for repo in ['the-omega-institute/trureturing','google-deepmind/formal-conjectures','TheJustinSunPrize/awards','lefttosolve2/open-math-agents','conjectures-io/conjectures-contribution','1337isnot1337/solved-conjectures']:
 L[repo.split('/')[1]]='search/issues?per_page=100&q='+requests.utils.quote('repo:'+repo+' '+ghphrase+' in:title,body,comments')
L['personal']='search/repositories?per_page=100&q='+requests.utils.quote(ghphrase)
for a in refs:
 L['abs'+a]='https://arxiv.org/abs/'+a
 L['ss'+a]='https://api.semanticscholar.org/graph/v1/paper/arXiv:'+a+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 L['oa'+a]='https://api.openalex.org/works/https://doi.org/10.48550/arXiv.'+a
for i,d in enumerate(dois):
 L['ssdoi'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/DOI:'+d+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 L['oadoi'+str(i)]='https://api.openalex.org/works/https://doi.org/'+d
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:list(pool.map(get,L.items()))
for i in root.glob("oa*"):
 try:
  oa=json.loads(i.read_text())['id'].split('/')[-1]
  get(('cites'+i.name[2:],'https://api.openalex.org/works?per_page=200&filter=cites:'+oa))
 except:pass
