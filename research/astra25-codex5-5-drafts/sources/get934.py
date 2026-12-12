import os,requests,subprocess,concurrent.futures,json,sys
from pathlib import Path
root=Path(os.environ['T'])/'934'
root.mkdir(exist_ok=True)
from public_sources import fetch
def get(args):
 return fetch(args, root)
L={'status':'https://www.erdosproblems.com/934','thread':'https://www.erdosproblems.com/forum/thread/934','primary.pdf':'https://www.renyi.hu/~p_erdos/1988-27.pdf','eap':'https://www.erdosproblemaday.com/report/934','aix':'https://aixiv.online/problems/erdos-934','ulam.pdf':'https://www.ulam.ai/research/erdos934.pdf','formal':'https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/934.lean','openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','wiki':'https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0934','mathdisc':'https://mathdiscoveries.org','claim':'repos/1337isnot1337/solved-conjectures/issues/1357/comments?per_page=100','wikipedia':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','cambie':'https://sites.google.com/view/stijncambie/publications','omega':'https://trureturing.org/research'}
for ar in ['2103.11898','2607.02698','2608.03965','2608.27253']:
 L['ar'+ar+'.pdf']='https://arxiv.org/pdf/'+ar
 L['abs'+ar]='https://arxiv.org/abs/'+ar
 L['ss'+ar]='https://api.semanticscholar.org/graph/v1/paper/arXiv:'+ar+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 L['oa'+ar]='https://api.openalex.org/works/https://doi.org/10.48550/arXiv.'+ar
for j,q in enumerate(['"line graph diameter"','"Erdos 934"','"edge diameter" Cambie','"253/225" diameter','"Erdős 934"']):
 q=requests.utils.quote(q)
 L['datacite'+str(j)]='https://api.datacite.org/dois?query='+q+'&page%5Bsize%5D=75'
 if j in [0,1,4]:
  L['hex'+str(j)]='https://hexagonmath.org/api/v1/works?q='+q+'&per_page=100'
  L['pal'+str(j)]='https://data.palomar-registry.org/api/v1/results?q='+q
L['dataValency']='https://api.datacite.org/dois?query=prefix:10.83295%20AND%20diameter&page%5Bsize%5D=100'
for repo in ['the-omega-institute/trureturing','google-deepmind/formal-conjectures','TheJustinSunPrize/awards','lefttosolve2/open-math-agents','1337isnot1337/solved-conjectures']:
 L[repo.split('/')[1]]='search/issues?per_page=60&q='+requests.utils.quote('repo:'+repo+' "Erdos 934" OR "Erdős 934" OR "line graph diameter" OR "2607.02698" OR "2103.11898" in:title,body,comments')
L['personal']='search/repositories?per_page=60&q='+requests.utils.quote('erdos-934 OR erdos934 OR "line graph diameter"')
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool: list(pool.map(get,L.items()))
for f in root.glob('*.pdf'):
 if f.read_bytes()[:4]==b'%PDF':subprocess.run(['pdftotext','-layout',str(f),str(f.with_suffix('.txt'))])
