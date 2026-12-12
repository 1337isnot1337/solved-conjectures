import requests,json,re,subprocess,concurrent.futures,urllib.parse as up,sys
from pathlib import Path
from pypdf import PdfReader
u=up.quote
d=['10.1080/03081088108817413','10.1080/03081088308817488','10.1016/j.laa.2005.02.030']
api={'conj':'https://yair-lavi.com/mincs-list/problem-13/index.html','personal':'https://yair-lavi.com/publications/real-van-der-waerden-radius/index.html','paper.pdf':'https://hexagonmath.org/pdf/2612.00614v1','aix':'https://aixiv.online/problems/mincs-problem-13-on-real-van-der-waerden-radius','arx':'https://export.arxiv.org/api/query?search_query=all:%22van%20der%20Waerden%20radius%22&max_results=40','arx2':'https://export.arxiv.org/api/query?search_query=au:Lavi_Y+AND+all:permanent&max_results=40','cross':'https://api.crossref.org/works?query.bibliographic=real%20van%20der%20Waerden%20radius%20permanent%20Lavi&rows=40','day':'https://erdosproblemaday.com','disco':'https://mathdiscoveries.org','erdos':'https://www.erdosproblems.com/search?q=Sinkhorn','om':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','hxid':'https://hexagonmath.org/api/v1/works/2612.00614'}
for i,k in enumerate(d):
 api['ss'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/DOI:'+k+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 api['oa'+str(i)]='https://api.openalex.org/works/https://doi.org/'+k
 api['xc'+str(i)]='https://opencitations.net/index/api/v2/citations/doi:'+k
for i,k in enumerate(['"van der Waerden radius"','"permanent" AND "Sinkhorn"','"permanent" AND "van der Waerden"','"permanent" AND "Frobenius radius"','"real permanent"','"Submatrix permanents"','"Minc" AND "Lavi"','creators.name:Lavi AND titles.title:permanent*','creators.name:Sinkhorn AND titles.title:permanent*','"Frobenius" AND "centered" AND "permanent"','"real van der Waerden"','"2612.00614"']):
 api['dc'+str(i)]='https://api.datacite.org/dois?query='+u(k)+'&page%5Bsize%5D=100'
for i,k in enumerate(['van der Waerden radius','Sinkhorn','real permanent','Minc 13','Lavi','doubly stochastic','sums of subpermanents']):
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
