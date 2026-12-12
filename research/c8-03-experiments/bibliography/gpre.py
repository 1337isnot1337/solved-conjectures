import requests,concurrent.futures,os,json,pathlib,time,sys
from urllib.parse import quote
P=pathlib.Path('.')
def call(pair):
 k,u=pair
 try:
  r=requests.get(u,timeout=27,headers={'User-Agent':'research-scope-check/1.0 (public mathematical scholarship)'})
  if r.ok and len(r.content)>0:(P/k).write_bytes(r.content)
  print(k,r.status_code,len(r.content),flush=True)
 except Exception as e:print(k,str(e)[:120])
q={"arxiv":"https://arxiv.org/abs/2611.26037","primary.pdf":"https://arxiv.org/pdf/2611.26037v1","latest.pdf":"https://arxiv.org/pdf/2611.26037","ss":"https://api.semanticscholar.org/graph/v1/paper/arXiv:2611.26037/citations?fields=title,externalIds,publicationDate,abstract&limit=1000","oa":"https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2611.26037","oasearch":"https://api.openalex.org/works?search=Moore%20bound%20degree%20diameter%20defect%20Garbe","openai":"https://raw.githubusercontent.com/openai/math/main/CONTENTS.md","wiki":"https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics","mathdisc":"https://mathdiscoveries.org/","oeis":"https://oeis.org/search?q=Moore+bound+diameter&fmt=json","aixiv":"https://aixiv.online/"}
for i,term in enumerate(['"2611.26037"','"Garbe" AND "Moore"','"diameter three" AND "defect"','"degree-diameter" AND "Moore"','"Moore bound" AND "defect"','"Moore graph" AND "girth"']):
 q['dc'+str(i)]='https://api.datacite.org/dois?query='+quote(term)+'&page%5Bsize%5D=75'
for i,term in enumerate(['2611.26037','Moore bound','Garbe','degree-diameter']):
 q['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+quote(term)
 q['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+quote(term)+'&per_page=100'
with concurrent.futures.ThreadPoolExecutor(4) as e:list(e.map(call,q.items()))
if P.joinpath('oa').exists():
 m=json.load(open('oa'))
 call(('citing','https://api.openalex.org/works?filter=cites:'+m['id'].split('/')[-1]+'&per_page=200'))
if P.joinpath('primary.pdf').exists():
 import fitz
 d=fitz.open('primary.pdf')
 open('primary.txt','w').write('\n'.join(p.get_text() for p in d))
 if len(d)>=21:print(d[20].get_text()[:870])
