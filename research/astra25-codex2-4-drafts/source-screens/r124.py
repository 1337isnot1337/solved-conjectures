from concurrent.futures import ThreadPoolExecutor
from urllib.parse import quote
from urllib.request import Request,urlopen
import pathlib,sys, json,subprocess,re
d=pathlib.Path('r124');d.mkdir(exist_ok=True)
todo={
'primary.pdf':'https://matwbn.icm.edu.pl/ksiazki/aa/aa77/aa7722.pdf',
'fan.pdf':'https://arxiv.org/pdf/2607.14071v7',
'bs.pdf':'https://people.math.osu.edu/bergelson.1/BS_CompleteSets.pdf',
'forum':'https://www.erdosproblems.com/forum/thread/124',
'claims':'https://www.erdosproblems.com/forum/thread/124/proof-claims',
'ep124':'https://www.erdosproblems.com/124',
'google':'https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/124.lean',
'oa':'https://api.openalex.org/works/https://doi.org/10.4064/aa-77-2-133-138',
'ss':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.4064/aa-77-2-133-138/citations?fields=title,year,abstract&limit=100',
'trail':'https://erdosproblemaday.com/report/124',
'aixiv':'https://aixiv.online/problems/erdos-124',
'cairn':'https://cairn-commons.com/problems/erdos-124',
'hexk':'https://hexagonmath.org/api/v1/works?q=124&per_page=100',
'ulam':'https://www.ulam.ai/research/erdos124.pdf',
'cross':'https://api.crossref.org/works/10.4064/aa-77-2-133-138'}
for i,q in enumerate(['"complete sets of powers"','"Burr" AND "Graham" AND "powers"','"Erdos" AND "124" AND "powers"','"2607.14071"','"strong completeness" AND "powers"','"complete sequences" AND "integer powers"']):
 todo['datacite'+str(i)]='https://api.datacite.org/dois?query='+quote(q)+'&page%5Bsize%5D=50'
for i,q in enumerate(['complete sequences of sets of integer powers','Erdős 124','Burr Erdős Graham Li','strong completeness','2607.14071']):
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
for k in ('sailsrc/openai','sailsrc/mathdisc','sailsrc/wiki','binsrc/lee','binsrc/omega','binsrc/mth','r124/alon','r124/pham'):
 if pathlib.Path(k).exists():
  s=pathlib.Path(k).read_text()
  print(k, re.findall(r'.{0,40}(?:complete.{1,20}powers|Burr.{1,6}Erd.s|erd.s.?.?124\b|2607.14071).{0,60}',s,re.I)[:6])
