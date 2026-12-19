from concurrent.futures import ThreadPoolExecutor
from urllib.parse import quote
from urllib.request import Request,urlopen
import pathlib,sys, json,subprocess
d=pathlib.Path('sailsrc');d.mkdir(exist_ok=True)
todo={'datacite1':'https://api.datacite.org/dois?query=steiner%20AND%20sail%20AND%20Ramsey&page%5Bsize%5D=50','datacite2':'https://api.datacite.org/dois?query=%22Steiner%20triple%20systems%22%20AND%20%22Ramsey%22&page%5Bsize%5D=50','hexagon':'https://hexagonmath.org/api/v1/works?q=steiner%20triple&per_page=100','palomar':'https://data.palomar-registry.org/api/v1/results?q=Steiner%20triple','openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','sarkozy.pdf':'https://real.mtak.hu/162638/1/98.pdf','granath.pdf':'https://users.renyi.hu/~gyarfas/Cikkek/182_jcd1.pdf','survey.pdf':'https://real.mtak.hu/162708/1/ejc40.pdf','ss1':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.1002/jcd.21585/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','ss2':'https://api.semanticscholar.org/graph/v1/paper/arXiv:2011.13678/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','omega':'https://trureturing.org/research','mathdisc':'https://mathdiscoveries.org','wicket.pdf':'https://arxiv.org/pdf/2011.13678','dukesh.pdf':'https://arxiv.org/pdf/1908.11076v2','valency':'https://api.datacite.org/dois?query=prefix:10.83295%20AND%20%22Steiner%20triple%22&page%5Bsize%5D=50'}
for w in 'W2755279689 W3107619927 W4296905093 W4318016882'.split():
 todo[w]='https://api.openalex.org/works?filter=cites:'+w+'&per_page=100&select=doi,title,abstract_inverted_index'
def fetch(k):
 try:
  if not (d/k).exists():
   req=Request(todo[k],headers={'User-Agent':'Research bibliography (https://github.com/1337isnot1337/solved-conjectures)'})
   content=urlopen(req,timeout=28).read()
   (d/k).write_bytes(content)
  data=(d/k).read_bytes()
  if data.startswith(b'%PDF'):subprocess.run(['pdftotext',str(d/k),str(d/(k+'.txt'))])
  print(k,len(data),data[:36],flush=True)
 except Exception as e: print(k,repr(e),flush=True)
with ThreadPoolExecutor(5) as p: list(p.map(fetch,todo))
