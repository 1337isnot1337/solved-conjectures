from concurrent.futures import ThreadPoolExecutor
from urllib.parse import quote
from urllib.request import Request,urlopen
import pathlib,sys, json,subprocess,re
d=pathlib.Path('r1813');d.mkdir(exist_ok=True)

todo={'ruzsa.pdf':'https://www.impan.pl/shop/publication/transaction/download/product/107061',
'hhp.pdf':'https://ajc.maths.uq.edu.au/pdf/74/ajc_v74_p001.pdf',
'heg.pdf':'https://matwbn.icm.edu.pl/ksiazki/aa/aa69/aa6923.pdf',
'new.pdf':'https://arxiv.org/pdf/2609.14630',
'hegold':'https://link.springer.com/article/10.1007/BF00053695',
'oa':'https://api.openalex.org/works/https://doi.org/10.4064/aa-58-2-169-172',
'ss':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.4064/aa-58-2-169-172/citations?fields=title,year,abstract&limit=1000',
'ss2':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.1007/BF00053695/citations?fields=title,year,abstract&limit=1000',
'cross':'https://api.crossref.org/works/10.4064/aa-58-2-169-172',
'hegrest':'https://api.crossref.org/works/10.1007/BF00053695'}
for i,q in enumerate(['"density" AND "subset sums" AND "Ruzsa"','"Hegyvári" AND "sequences" AND "sums"','"density of subset sums"','"density" AND "subsequence sums"','"Zannier" AND "bounded gaps"','prefix:10.83295 AND "Ruzsa"','"10.4064/aa-58-2-169-172"']):
 todo['datacite'+str(i)]='https://api.datacite.org/dois?query='+quote(q)+'&page%5Bsize%5D=50'
for i,q in enumerate(['density of subset sums','density of subsequence sums','Hegyvári','Zannier Ruzsa','bounded gaps subset sums']):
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
