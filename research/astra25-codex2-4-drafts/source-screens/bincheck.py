from concurrent.futures import ThreadPoolExecutor
from urllib.parse import quote
from urllib.request import Request,urlopen
import pathlib,sys, json,subprocess
d=pathlib.Path('binsrc');d.mkdir(exist_ok=True)
todo={'original.pdf':'https://arxiv.org/pdf/2307.06914v2','primary.html':'https://doi.org/10.1017/S0305004125000106','tafula.pdf':'https://arxiv.org/pdf/2609.11848','nathanson.pdf':'https://arxiv.org/pdf/2101.01034','valency':'https://api.datacite.org/dois?query=prefix:10.83295%20AND%20Sidon&page%5Bsize%5D=50','arxiv':'https://export.arxiv.org/api/query?search_query=all:%22Sidon%20sets%20for%20linear%20forms%22&max_results=60','yufei':'https://yufeizhao.com/papers/','omega':'https://trureturing.org/research','lee':'https://api.github.com/repos/LeeMarshall1113/ai-math-results/releases?per_page=100','mth':'https://api.github.com/repos/leanprover-community/mathlib4/git/trees/master?recursive=1'}
for i,q in enumerate(['"binomial equation" AND "progressions"','"Sidon sets for linear forms"','"weighted Sidon"','"Tidor" AND "Uniform sets"','"Deng" AND "binomial equations"','"few progressions"']):
 todo['datacite'+str(i)]='https://api.datacite.org/dois?query='+quote(q)+'&page%5Bsize%5D=50'
for i,q in enumerate(['Sidon','binomial equation','2307.06914']):
 todo['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+quote(q)+'&per_page=100'
 todo['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+quote(q)
for i,q in enumerate(['arXiv:2307.06914','DOI:10.1017/S0305004125000106','DOI:10.1016/j.jnt.2021.11.011']):
 todo['ss'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/'+q+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
for k,doi in enumerate(['10.1017/S0305004125000106','10.1016/j.jnt.2021.11.011','10.48550/arXiv.2307.06914']):
 todo['oa'+str(k)]='https://api.openalex.org/works/https://doi.org/'+doi
 todo['cr'+str(k)]='https://api.crossref.org/works/'+doi
def fetch(k):
 try:
  if not (d/k).exists():
   req=Request(todo[k],headers={'User-Agent':'Research bibliography (https://github.com/1337isnot1337/solved-conjectures)'})
   content=urlopen(req,timeout=28).read()
   (d/k).write_bytes(content)
  data=(d/k).read_bytes()
  if False:pass
  print(k,len(data),data[:36],flush=True)
 except Exception as e: print(k,repr(e),flush=True)
with ThreadPoolExecutor(5) as p: list(p.map(fetch,todo))
import pymupdf
for f in d.glob('*.pdf'):
 f.with_suffix('.txt').write_text('\n'.join(page.get_text() for page in pymupdf.open(f)))
