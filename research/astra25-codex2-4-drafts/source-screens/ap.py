from concurrent.futures import ThreadPoolExecutor
from urllib.parse import quote
from urllib.request import Request,urlopen
import pathlib,sys, json,subprocess,re
d=pathlib.Path('apsrc');d.mkdir(exist_ok=True)
todo={'primary.pdf':'https://arxiv.org/pdf/2509.02561v1','authors.pdf':'https://web.math.princeton.edu/~nalon/PDFS/randomss6.pdf','current.pdf':'https://arxiv.org/pdf/2509.02561','ss':'https://api.semanticscholar.org/graph/v1/paper/arXiv:2509.02561/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','oa':'https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2509.02561','cross':'https://api.crossref.org/works?query.title=Random%20Cayley%20graphs%20and%20random%20sumsets&rows=5','alon':'https://web.math.princeton.edu/~nalon/','pham':'https://huypham.net/','arxiv':'https://arxiv.org/abs/2509.02561'}
for i,q in enumerate(['"random Cayley graphs" AND "sumsets"','"Alon" AND "Pham" AND "small doubling"','"covering" AND "small doubling" AND "sumsets"','"2509.02561"','prefix:10.83295 AND "sumsets"','"inner containers" AND "sumsets"','"random sumsets"']):
 todo['datacite'+str(i)]='https://api.datacite.org/dois?query='+quote(q)+'&page%5Bsize%5D=50'
for i,q in enumerate(['random Cayley','sumsets','2509.02561']):
 todo['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+quote(q)+'&per_page=100'
 todo['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+quote(q)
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
if (d/'oa').is_file():
 todo['oa-cites']='https://api.openalex.org/works?filter=cites:'+json.loads((d/'oa').read_text())['id'].split('/')[-1]+'&per_page=100&select=doi,title,abstract_inverted_index'
 fetch('oa-cites')
for f in sorted(d.iterdir()):
 k=f.name
 if k[:2] in ('ss','he','pa','da','cr') or k=='oa-cites':
  try:a=json.loads(f.read_text())
  except:continue
  print(k,[x.get('citingPaper',x).get('title') or x.get('attributes',{}).get('titles',[{}])[0].get('title') for x in a.get('data',a.get('works',a.get('results',a.get('entries',a.get('message',{}).get('items',[])))))][:19])
for k in ('sailsrc/openai','sailsrc/mathdisc','sailsrc/wiki','binsrc/lee','binsrc/omega','binsrc/mth','apsrc/alon','apsrc/pham'):
 if pathlib.Path(k).exists():
  s=pathlib.Path(k).read_text()
  print(k, re.findall(r'.{0,40}(?:random Cayley|random sumsets|small.doubling sumsets|2509\.02561).{0,60}',s,re.I)[:6])
