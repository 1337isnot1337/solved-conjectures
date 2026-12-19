from concurrent.futures import ThreadPoolExecutor
from urllib.parse import quote
from urllib.request import Request,urlopen
import pathlib,sys,json,subprocess
d=pathlib.Path('ruzsrc');d.mkdir(exist_ok=True)
todo={'green.pdf':'https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf','ko':'https://api.semanticscholar.org/graph/v1/paper/arXiv:2408.10881/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','OAc':'https://api.openalex.org/works?filter=cites:'+json.loads((d/'oa').read_text())['id'].split('/')[-1]+'&per_page=200&select=doi,title,abstract_inverted_index','yufei':'https://yufeizhao.com/','green':'https://people.maths.ox.ac.uk/greenbj/','kosa':'https://arxiv.org/abs/2408.10881'}
for i,q in enumerate(['"x+2y+3z" AND "Zhao"','"symmetric linear equations" AND "Sidon"','"symmetric linear equations" AND "Ruzsa"','"Zhao" AND "Ruzsa" AND "non-trivial solutions"']):
 todo['extra'+str(i)]='https://api.datacite.org/dois?query='+quote(q)+'&page%5Bsize%5D=50'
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
for f in d.glob('green.pdf'):
 f.with_suffix('.txt').write_text('\n'.join(page.get_text() for page in pymupdf.open(f)))
