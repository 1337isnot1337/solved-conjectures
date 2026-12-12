import requests,json,re,subprocess,concurrent.futures,urllib.parse as up,sys
from pathlib import Path
from pypdf import PdfReader
u=up.quote
api={
'bc.pdf':'https://www.sfu.ca/~schoia/paper/cyclo1.pdf',
'bc2.pdf':'https://www.sfu.ca/~schoia/paper/cyclo2.pdf',
'hc.pdf':'https://arxiv.org/pdf/1807.11693',
'ai.pdf':'https://aixiv.online/pdf/2610.02777',
'aix':'https://aixiv.online/abs/2610.02777',
'fter':'https://zenodo.org/records/24850536',
'ftdc':'https://api.datacite.org/dois/10.5281/zenodo.24850536',
'cross':'https://api.crossref.org/works?query.bibliographic=Borwein%20Choi%20cyclotomic%20Littlewood%20polynomial&rows=60',
'author':'https://www.sfu.ca/~schoia/',
'arxiv':'https://export.arxiv.org/api/query?search_query=all:%22cyclotomic%20Littlewood%22&max_results=100',
'omega':'https://trureturing.org/research','om':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md',
'disco':'https://mathdiscoveries.org','day':'https://erdosproblemaday.com',
'crit':'https://api.semanticscholar.org/graph/v1/paper/search/bulk?query=cyclotomic+Littlewood&fields=title,abstract',
'oaft':'https://api.openalex.org/works?search=cyclotomic%20littlewood%20borwein&per_page=100',
'oeis':'https://oeis.org/search?q=cyclotomic+littlewood&fmt=json','wiki':'https://en.wikipedia.org/wiki/Littlewood_polynomial'}
d=['10.1080/10586458.1999.10504628','10.48550/arXiv.1807.11693','10.5281/zenodo.24850536']
for i,k in enumerate(d):
 api['ss'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/DOI:'+k+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 api['oa'+str(i)]='https://api.openalex.org/works/https://doi.org/'+k
 api['oc'+str(i)]='https://api.opencitations.net/index/v2/citations/doi:'+k
for i,k in enumerate(['"cyclotomic Littlewood"','"Littlewood cyclotomic"','"Borwein" AND "Choi" AND "cyclotomic"','"cyclotomic" AND "coefficients" AND "Littlewood"','"1807.11693"','"24850536"','"Borwein-Choi"','"10504628" AND "Choi"','"Littlewood" AND "roots of unity"','"Fathi" AND "cyclotomic"','"2610.02777" AND "Littlewood"','"Borwein and Choi" AND "Littlewood"']):
 api['dc'+str(i)]='https://api.datacite.org/dois?query='+u(k)+'&page%5Bsize%5D=100'
for i,k in enumerate(['cyclotomic Littlewood','Littlewood cyclotomic','Borwein Choi','Borwein','cyclotomic polynomials','1807.11693','Littlewood','Fathi']):
 api['hx'+str(i)]='https://hexagonmath.org/api/v1/works?per_page=100&q='+u(k)
 api['pa'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+u(k)
def get(k):
 try:
  r=requests.get(api[k],timeout=25)
  Path(k).write_bytes(r.content);print(k,r.status_code,len(r.content),flush=True)
  if k.startswith('oa') and r.ok:
   j=r.json();print(k,j['title'],j.get('cited_by_count'),flush=True);api['c'+k]='https://api.openalex.org/works?filter=cites:'+j['id'].split('/')[-1]+'&per_page=200';get('c'+k)
  if k.endswith('pdf') and r.ok:
   t=''.join('\n\nPAGE %s\n'%(i+1)+p.extract_text() for i,p in enumerate(PdfReader(k).pages));Path(k[:-3]+'txt').write_text(t)
 except Exception as e:print(k,str(e)[:130],flush=True)
with concurrent.futures.ThreadPoolExecutor(3) as ex:list(ex.map(get,list(api)))
