import requests,concurrent.futures,os,json,pathlib,time,sys
from urllib.parse import quote
P=pathlib.Path('.')
def call(pair):
 k,u=pair
 try:
  r=requests.get(u,timeout=45,headers={'User-Agent':'research-audit/1.0 (public mathematical literature)'})
  if r.ok and len(r.content)>0:(P/k).write_bytes(r.content)
  print(k,r.status_code,len(r.content),flush=True)
 except Exception as e:print(k,str(e)[:120])
q={a+'.pdf':'https://arxiv.org/pdf/'+b for a,b in [('lo','1711.08214'),('zh','2612.00775'),('rec','2611.21966'),('ghh','1907.00033'),('stability','2305.10595'),('k4','1605.06574')]}
q.update({'opg':'https://www.openproblemgarden.org/op/strong_colorability','abz.ps':'https://math.haifa.ac.il/berger/weightedisrs.ps','cross':'https://api.crossref.org/works?query.title=strong%20chromatic%20number&rows=50','pwg':'https://api.github.com/repos/zxcipo753/strong-chromatic-number-exponential-order/git/trees/HEAD?recursive=1'})
for i,ref in enumerate(["arXiv:1711.08214","arXiv:2612.00775","arXiv:1907.00033","DOI:10.1002/jgt.20300","DOI:10.1007/s00493-007-2086-y"]):
 q['ss'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/'+ref+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 q['oa'+str(i)]='https://api.openalex.org/works/https://doi.org/'+('10.48550/arXiv.'+ref[6:] if ref.startswith('arXiv:') else ref[4:])
for i,term in enumerate(['"strong chromatic number"','"strong coloring" AND "Haxell"','"strong colourability"','"independent transversals"','"strong colorability"','"strong colouring" AND "Aharoni"','"Peng" AND "Wu" AND "strong chromatic"','"packing independent transversals"']):
 q['dc'+str(i)]='https://api.datacite.org/dois?query='+quote(term)+'&page%5Bsize%5D=100'
for i,term in enumerate(['strong colorability','strong chromatic number','independent transversals','Haxell']):
 q['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+quote(term)
 q['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+quote(term)+'&per_page=100'
for rid in ['25035559','25027435','25036525']:
 q['zen'+rid]='https://zenodo.org/api/records/'+rid
 q['d'+rid]='https://api.datacite.org/dois/10.5281/zenodo.'+rid
with concurrent.futures.ThreadPoolExecutor(3) as e:list(e.map(call,q.items()))
from bs4 import BeautifulSoup
if P.joinpath('opg').exists():open('opg.txt','w').write(BeautifulSoup(open('opg',"rb").read(),'html.parser').get_text(' ',strip=True))
for i in range(5):
 if P.joinpath('oa'+str(i)).exists():
  m=json.load(open('oa'+str(i)))
  call(('citing'+str(i),'https://api.openalex.org/works?filter=cites:'+m['id'].split('/')[-1]+'&per_page=200'))
for f in P.glob('zen*'):
 for itm in json.load(open(f))['files']:
  if itm['key'].endswith('.pdf'):call((f.name+'.pdf',itm['links']['self']))
import pymupdf
for nm in P.glob('*.pdf'):
 try:
  d=pymupdf.open(nm)
  open(nm.stem+'.txt','w').write('\n'.join(p.get_text() for p in d))
 except Exception as e:print(nm,e)
