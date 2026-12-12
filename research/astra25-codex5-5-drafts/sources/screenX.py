import os, requests, subprocess, concurrent.futures, json, sys
from pathlib import Path
from public_sources import fetch

def get(args):
 return fetch(args, root, retry=True)

target=sys.argv[1]
if target not in ('dtz', 'dice'): raise ValueError("Unknown search")
root=Path(os.environ['T'])/target
root.mkdir(exist_ok=True)
L={'wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','omega':'https://trureturing.org/research'}
if target=='dtz':
 qs=['"Deng" "Tidor" "Zhao"','"binomial equation"','"Sidon sets for linear forms"','"weighted Sidon"','"2307.06914"']
 word='Sidon';ghphrase='"binomial equation" OR "weighted Sidon" OR "2307.06914" OR "Sidon sets for linear forms"';nr=1447
 L.update({'dtz.pdf':'https://arxiv.org/pdf/2307.06914','journal':'https://doi.org/10.1017/S0305004125000106','nath':'https://www.theoryofnumbers.com/melnathanson/pdfs/nath2022-200.pdf','zhao':'https://yufeizhao.com/papers/','tidor':'https://www.dpmms.cam.ac.uk/~jft28/','aix':'https://aixiv.online/search?q=binomial+equation','cross':'https://api.crossref.org/works/10.1017/S0305004125000106'})
 refs=['2307.06914','2101.01034','2609.11848','2607.20753']
 dois=['10.1017/S0305004125000106','10.1016/j.jnt.2021.11.011']
elif target=='dice':
 qs=['"unfair dice"','"Letac" "dice"','"Green" "uniform" "dice"','"unfair" "polynomial"','"0-1 polynomial conjecture"']
 word='dice';ghphrase='"Letac" OR "unfair dice" OR "unfair 0-1"';nr=1491
 L.update({'green.pdf':'https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf','mo':'https://mathoverflow.net/questions/339137','se':'https://math.stackexchange.com/questions/3325163','octo':'https://raw.githubusercontent.com/octonion/unfair_dice/main/README.md','octotree':'repos/octonion/unfair_dice/git/trees/main?recursive=1','octoissues':'repos/octonion/unfair_dice/issues?state=all&per_page=100','aix':'https://aixiv.online/search?q=unfair+dice','totally.pdf':'https://hexagonmath.org/pdf/2612.00827v1','tri.pdf':'https://hexagonmath.org/pdf/2611.00674v1'})
 import re
 refs=list(set(re.findall(r"arxiv.org/(?:pdf|abs)/([0-9]{4}\.[0-9]{4,5})",'\n'.join(i.read_text() for i in Path('research/letac-unfair-dice').glob('*.md')))))
 dois=[]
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
