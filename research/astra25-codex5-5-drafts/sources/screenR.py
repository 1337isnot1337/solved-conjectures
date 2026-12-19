import os, requests, subprocess, concurrent.futures, json, sys
from pathlib import Path
from public_sources import fetch

def get(args):
 return fetch(args, root, retry=True)

target=sys.argv[1]
if target not in ('ruzsa',): raise ValueError("Unknown search")
root=Path(os.environ['T'])/target
root.mkdir(exist_ok=True)
L={'wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','omega':'https://trureturing.org/research'}
if target=='ruzsa':
 qs=['"Ruzsa" "representation function"','"sublogarithmic representation"','"Ruzsa" "Problem 2.8"','"two-sided" "additive bases"','"Ruzsa" "stability" "logarithm"']
 word='Ruzsa';ghphrase='"sublogarithmic representation" OR "Ruzsa" "Problem 2.8" OR "2612.00888" OR "Ruzsa" "slow bases"';nr=1533
 L.update({'ruzsa.pdf':'https://www.imo.universite-paris-saclay.fr/media/filer_public/9e/65/9e659f35-dad7-4d8c-9e10-ab5b06125011/groupe-de-travail-en-theorie-analytique-et-elementaire-des-nombres_1987-1988.pdf','aix':'https://aixiv.online/problems/ruzsas-problem-2-8-on-representation-functions-of-order-log-n-log-log-n','ruzsa':'https://www.renyi.hu/~ruzsa/','cross':'https://api.crossref.org/works?query.bibliographic=Ruzsa+representation+function+sublogarithmic','astronage.pdf':'https://hexagonmath.org/pdf/2612.00888v1','fang.pdf':'https://hexagonmath.org/pdf/2612.01081v1','asrepo':'repos/Asaka-Astronage/erdos-logarithmic-representations','asprs':'repos/Asaka-Astronage/erdos-logarithmic-representations/issues?state=all&per_page=100','asreadme':'https://raw.githubusercontent.com/Asaka-Astronage/erdos-logarithmic-representations/main/README.md','openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','mathdisc':'https://mathdiscoveries.org','pris':'https://www.erdosproblems.com/66','social':'https://www.erdosproblems.com/forum/thread/66'})
 refs=['2405.01530','2607.16613','0909.5024']
 dois=['10.37236/13']
L['claim']='repos/1337isnot1337/solved-conjectures/issues/'+str(nr)+'/comments?per_page=100'
for i,q in enumerate(qs):
 q=requests.utils.quote(q)
 L['datacite'+str(i)]='https://api.datacite.org/dois?query='+q+'&page%5Bsize%5D=100'
 if i!=4:
  L['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+q+'&per_page=100'
  L['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+q
L['valency']='https://api.datacite.org/dois?query=prefix:10.83295%20AND%20'+word+'&page%5Bsize%5D=100'
for repo in ['the-omega-institute/trureturing','google-deepmind/formal-conjectures','TheJustinSunPrize/awards','lefttosolve2/open-math-agents','1337isnot1337/solved-conjectures']:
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
