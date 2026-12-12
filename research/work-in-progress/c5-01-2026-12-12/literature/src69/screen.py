import requests,json,re,subprocess,concurrent.futures,urllib.parse as up,sys
from pathlib import Path
from pypdf import PdfReader
u=up.quote
api={
'e.pdf':'https://www.renyi.hu/~p_erdos/1980-30.pdf',
'list.pdf':'https://arxiv.org/pdf/2603.01020',
'frac.pdf':'https://arxiv.org/pdf/1510.05982',
'ep':'https://www.erdosproblems.com/761','forum':'https://www.erdosproblems.com/forum/thread/761',
'day':'https://erdosproblemaday.com/report/761',
'wiki':'https://erdosproblems.ai/wiki/problems/graph_theory/E0761',
'wiki2':'https://en.wikipedia.org/wiki/Dichromatic_number',
'xgpt':'https://raw.githubusercontent.com/neelsomani/gpt-erdos/main/data/solutions/761/candidate_solution.md',
'aix':'https://aixiv.online/problems/erdos-problem-761',
'mathdb':'https://mathdb.com/p/373385/erdos-neumann-lara-conjecture-on-chromatic-and-dichromatic-n',
'formal':'https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/761.lean',
'cross':'https://api.crossref.org/works?query.bibliographic=Neumann-Lara%20orientations%20dichromatic%20number%20Erdos&rows=70',
'arxiv':'https://export.arxiv.org/api/query?search_query=all:%22Neumann-Lara%22&max_results=150',
'omega':'https://trureturing.org/research','om':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md',
'disco':'https://mathdiscoveries.org',
'crit':'https://api.semanticscholar.org/graph/v1/paper/search/bulk?query=Neumann+Lara+dichromatic&fields=title,abstract',
'oaft':'https://api.openalex.org/works?search=Neumann%20Lara%20dichromatic%20orientation&per_page=100',
'oeis':'https://oeis.org/search?q=dichromatic&fmt=json'}
d=['10.48550/arXiv.2603.01020','10.48550/arXiv.1510.05982','10.1016/S0167-5060(08)70393-5']
for i,k in enumerate(d):
 api['ss'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/DOI:'+k+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 api['oa'+str(i)]='https://api.openalex.org/works/https://doi.org/'+k
 api['oc'+str(i)]='https://api.opencitations.net/index/v2/citations/doi:'+k
for i,k in enumerate(['Neumann-Lara','dichromatic number','Erdos 761','Erdős 761','2603.01020','acyclic colours','chromatic orientations','fractional dichromatic','Neumann Lara','1510.05982','dicolouring','10.69992 AND dichromatic']):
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
