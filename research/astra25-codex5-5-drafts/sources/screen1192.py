import os, requests, subprocess, concurrent.futures, json, sys
from pathlib import Path
from public_sources import fetch

def get(args):
 return fetch(args, root, retry=True)

target=sys.argv[1]
if target not in ('1192',): raise ValueError("Unknown search")
root=Path(os.environ['T'])/target
root.mkdir(exist_ok=True)
L={'wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','omega':'https://trureturing.org/research'}
if target=='1192':
 qs=['"Erdős" "1192"','"square mean" "additive" basis','"A just basis"','"representation function" "additive bases"','"higher order" "asymptotic basis"']
 word='1192';ghphrase='"Erdos 1192" OR "Erdős 1192" OR "square-mean" "basis" OR "Erdos1192" OR "1192" "representation"';nr=802
 L.update({'primary.pdf':'https://users.renyi.hu/~p_erdos/1980-03.pdf','aix':'https://aixiv.online/problems/erdos-1192','eap':'https://www.erdosproblemaday.com/report/1192','cross':'https://api.crossref.org/works?query.bibliographic=Erdos+square+mean+additive+bases+Ruzsa+representation+functions','formal':'https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/1192.lean','openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','mathdisc':'https://mathdiscoveries.org','pris':'https://www.erdosproblems.com/1192','social':'https://www.erdosproblems.com/forum/thread/1192','claims':'https://www.erdosproblems.com/forum/thread/1192/proof-claims','pr183':'repos/conjectures-io/conjectures-contribution/pulls/183','c183':'repos/conjectures-io/conjectures-contribution/issues/183/comments','jw':'https://raw.githubusercontent.com/jaredwilder/erdos1192-representation-energy/main/README.md','jm':'https://api.datacite.org/dois/10.5281/zenodo.24896112','hen':'https://api.datacite.org/dois/10.5281/zenodo.24988780','jmrec':'https://zenodo.org/api/records/24896112','henrec':'https://zenodo.org/api/records/24988780','prsrc':'https://raw.githubusercontent.com/conjectures-io/conjectures-contribution/f09936831f1b892a09e0c2ce3325bcbcf7100545/contributions/erdos-1192/da0f753c24cd3050928a0f61f595be5afc0a841ddcdcc5b2c66a3f57c95da24e/sources.md'})
 refs=['2607.11351','2301.12878','2308.12406','1805.05454','1703.05062','2104.12711']
 dois=['10.1007/BF01302934','10.1017/S0004972710000353','10.1112/S0010437X24007140']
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
