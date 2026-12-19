from concurrent.futures import ThreadPoolExecutor
from urllib.parse import quote
from urllib.request import Request,urlopen
import pathlib,sys,json,subprocess
d=pathlib.Path('ruzsrc');d.mkdir(exist_ok=True)
todo={'ruzsa.pdf':'https://matwbn.icm.edu.pl/ksiazki/aa/aa65/aa6537.pdf','ruzsa2.pdf':'https://matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7248.pdf','cross':'https://api.crossref.org/works?query.bibliographic=I.%20Ruzsa%20solving%20a%20linear%20equation%20in%20a%20set%20of%20integers%20I&rows=3','ss':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.4064/aa-65-3-259-282/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','oa':'https://api.openalex.org/works/https://doi.org/10.4064/aa-65-3-259-282','genus1':'https://arxiv.org/pdf/2606.30767','ssnath':'https://api.semanticscholar.org/graph/v1/paper/arXiv:2101.01034/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'}
for i,q in enumerate(['"genus" AND "Ruzsa" AND "equations"','"symmetric equations" AND "Ruzsa"','"genus conjecture" AND "Sidon"','"Ruzsa" AND "invariant equations"','prefix:10.83295 AND "Ruzsa"']):
 todo['datacite'+str(i)]='https://api.datacite.org/dois?query='+quote(q)+'&page%5Bsize%5D=50'
for i,q in enumerate(['Ruzsa genus','symmetric equations','Ruzsa','invariant equation']):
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
