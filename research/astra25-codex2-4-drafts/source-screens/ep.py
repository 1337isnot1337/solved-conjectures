from concurrent.futures import ThreadPoolExecutor
from urllib.parse import quote
from urllib.request import Request,urlopen
import pathlib,sys, json,subprocess,re
d=pathlib.Path('epsrc');d.mkdir(exist_ok=True)
todo={'primary.pdf':'https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf','forum':'https://www.erdosproblems.com/forum/thread/301','claims':'https://www.erdosproblems.com/forum/thread/301/proof-claims','ep':'https://www.erdosproblems.com/301','wikip':'https://erdosproblems.ai/wiki/problems/unit_fractions/E0301','oeis':'https://oeis.org/A390394','della':'https://raw.githubusercontent.com/donalddellapietra/erdos-301-proof/main/README.md','howe.pdf':'https://hexagonmath.org/pdf/2611.00752v1','signed.pdf':'https://hexagonmath.org/pdf/2611.00753v1','Jiang.pdf':'https://arxiv.org/pdf/2610.02945','ss':'https://api.semanticscholar.org/graph/v1/paper/arXiv:2610.02945/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','oa':'https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2610.02945','cross':'https://api.crossref.org/works?query.title=Unit%20Fraction%20Free%20Sets&rows=6','aixiv':'https://aixiv.online/abs/2611.02353','valency':'https://api.datacite.org/dois?query=prefix:10.83295%20AND%20%22unit%20fractions%22','daily':'https://www.erdosproblemaday.com/problem/301','ulam':'https://ulam.fun/problems/301','mathlib':'https://leanprover-community.github.io/mathlib4_docs/declarations/declaration-data.bmp'}
del todo['mathlib']
for i,q in enumerate(['"unit-fraction-free"','"reciprocal-sum-free"','"Erdos" AND "301" AND "reciprocal"','"Erdős" AND "301" AND "unit fraction"','"A390394"','"unit fraction" AND "Della Pietra"']):
 todo['datacite'+str(i)]='https://api.datacite.org/dois?query='+quote(q)+'&page%5Bsize%5D=50'
for i,q in enumerate(['unit fraction','reciprocal sum','Erdős 301','Egyptian fractions','reciprocal-sum-free']):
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
for k in ('sailsrc/openai','sailsrc/mathdisc','sailsrc/wiki','binsrc/lee','binsrc/omega','binsrc/mth','epsrc/alon','epsrc/pham'):
 if pathlib.Path(k).exists():
  s=pathlib.Path(k).read_text()
  print(k, re.findall(r'.{0,40}(?:unit.fraction.free|reciprocal.sum.free|erd.s.?.?301\b|A390394).{0,60}',s,re.I)[:6])
