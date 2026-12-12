from concurrent.futures import ThreadPoolExecutor
from urllib.parse import quote
from urllib.request import Request,urlopen
import pathlib,sys, json,subprocess,re
d=pathlib.Path('cubesrc');d.mkdir(exist_ok=True)
todo={'primary.pdf':'https://arxiv.org/pdf/1406.0606','HJLR.pdf':'https://arxiv.org/pdf/1406.2438','dom.pdf':'https://arxiv.org/pdf/2608.17851','bisections.pdf':'https://arxiv.org/pdf/2611.41176','ss':'https://api.semanticscholar.org/graph/v1/paper/arXiv:1406.0606/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','oa':'https://api.openalex.org/works/https://doi.org/10.48550/arXiv.1406.0606','cross':'https://api.crossref.org/works?query.title=Induced%20Cycles%20in%20Graphs&query.author=Henning&rows=6','cross1':'https://api.crossref.org/works?query.title=induced%202%20regular%20subgraphs%20cubic%20graphs&rows=9','oa2':'https://api.openalex.org/works?search=induced%20cycles%20vertex%20number%20cubic%20graphs&per_page=12&select=id,title,cited_by_count,doi','et':'https://www.sciencedirect.com/science/article/pii/S0096300325004266'}
for i,q in enumerate(['"induced cycles" AND "cubic graphs"','"induced 2-regular"','"induced cycles vertex number"','"Henning" AND "Joos" AND "Sasse"','"1406.0606"','"induced 2-regular subgraph" AND "cubic"','prefix:10.83295 AND "cubic graph"']):
 todo['datacite'+str(i)]='https://api.datacite.org/dois?query='+quote(q)+'&page%5Bsize%5D=50'
for i,q in enumerate(['induced cycles','cubic graph','2-regular','1406.0606']):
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
 if not f.read_bytes().startswith(b'%PDF'): continue
 f.with_suffix('.txt').write_text('\n'.join(page.get_text() for page in pymupdf.open(f)))
if (d/'oa').is_file():
 todo['oa-cites']='https://api.openalex.org/works?filter=cites:'+json.loads((d/'oa').read_text())['id'].split('/')[-1]+'&per_page=100&select=doi,title,abstract_inverted_index'
 fetch('oa-cites')
for f in sorted(d.iterdir()):
 k=f.name
 if k[:2] in ('ss','he','pa','da','cr') or k=='oa-cites':
  try:a=json.loads(f.read_text())
  except:continue
  print(k,[x.get('citingPaper',x).get('title') or x.get('attributes',{}).get('titles',[{}])[0].get('title') for x in a.get('data',a.get('works',a.get('results',a.get('entries',(a.get('message') or {}).get('items',[])))))][:19])
for k in ('sailsrc/openai','sailsrc/mathdisc','sailsrc/wiki','binsrc/lee','binsrc/omega','binsrc/mth','cubesrc/alon','cubesrc/pham'):
 if pathlib.Path(k).exists():
  s=pathlib.Path(k).read_text()
  print(k, re.findall(r'(?:induced.cycles.vertex|induced.2.regular|1406\.0606|induced.cycles.in.graphs)',s,re.I)[:6])
