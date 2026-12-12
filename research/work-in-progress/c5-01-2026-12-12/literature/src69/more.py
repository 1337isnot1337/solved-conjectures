import requests,json,re,subprocess,concurrent.futures,urllib.parse as up,sys
from pathlib import Path
from pypdf import PdfReader
u=up.quote
api={'ssj':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.1017/fms.2016.28/citations?fields=title,externalIds,publicationDate,abstract&limit=1000',
'ocj':'https://api.opencitations.net/index/v2/citations/doi:10.1017/fms.2016.28',
'val':'https://api.datacite.org/dois?query=10.83295%20AND%20dichromatic&page%5Bsize%5D=60',
'fr':'https://www.combinatorics.org/ojs/index.php/eljc/article/view/v32i3p1',
'fracjournal':'https://api.openalex.org/works/https://doi.org/10.1017/fms.2016.28',
'coch.pdf':'https://web.math.princeton.edu/~nalon/PDFS/cochrom2.pdf',
'aks':'https://www.erdosproblems.com/760',
'frp':'https://export.arxiv.org/api/query?search_query=all:%22dichromatic%20number%22&max_results=80'}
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
