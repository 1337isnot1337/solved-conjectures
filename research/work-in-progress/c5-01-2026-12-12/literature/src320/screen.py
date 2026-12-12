import requests,json,re,subprocess,concurrent.futures,urllib.parse as up,sys
from pathlib import Path
from pypdf import PdfReader
u=up.quote
api={
'p.pdf':'https://arxiv.org/pdf/2607.23754v2','abs':'https://arxiv.org/abs/2607.23754','latest.pdf':'https://arxiv.org/pdf/2607.23754','earlier.pdf':'https://arxiv.org/pdf/2607.23754v1','gen.pdf':'https://arxiv.org/pdf/2611.06699','aix':'https://aixiv.online/search?q=Gy%C3%A1rf%C3%A1s+Sumner','proof':'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/arxiv-2607.23754.lean',
'cross':'https://api.crossref.org/works?query.bibliographic=Adenwalla%20shift%20graphs%20Gyarfas-Sumner%20subgraphs&rows=60',

'arxiv':'https://export.arxiv.org/api/query?search_query=all:%22shift%20graphs%22&max_results=100',
'omega':'https://trureturing.org/research','om':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md',
'disco':'https://mathdiscoveries.org','day':'https://erdosproblemaday.com',
'crit':'https://api.semanticscholar.org/graph/v1/paper/search/bulk?query=shift+graphs+induced+trees&fields=title,abstract',
'oaft':'https://api.openalex.org/works?search=shift%20graphs%20Gyarfas%20Sumner&per_page=100',
'oeis':'https://oeis.org/search?q=shift+graphs&fmt=json','wiki':'https://en.wikipedia.org/wiki/Gy%C3%A1rf%C3%A1s%E2%80%93Sumner_conjecture'}
d=['10.48550/arXiv.2607.23754','10.48550/arXiv.2611.06699']
for i,k in enumerate(d):
 api['ss'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/DOI:'+k+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 api['oa'+str(i)]='https://api.openalex.org/works/https://doi.org/'+k
 api['oc'+str(i)]='https://api.opencitations.net/index/v2/citations/doi:'+k
for i,k in enumerate(['Adenwalla','2607.23754','shift graphs','shift graph','shift subgraphs','Gyárfás–Sumner','Gyarfas Sumner','Gyárfás AND Sumner','Set-defined graph','induced trees','Braunfeld AND Hons','tropical algebra graph','2611.06699','unions of shift','set-definable graphs']):
 api['dc'+str(i)]='https://api.datacite.org/dois?query='+u(k)+'&page%5Bsize%5D=100'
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
