import requests,json,re,subprocess,concurrent.futures,urllib.parse as up,sys
from pathlib import Path
from pypdf import PdfReader
u=up.quote
api={
'for.pdf':'https://arxiv.org/pdf/2607.24655v1',
'sun.pdf':'https://arxiv.org/pdf/math/0501451',
'bry.pdf':'https://arxiv.org/pdf/math/0604347',
'cross':'https://api.crossref.org/works?query.bibliographic=Sun%20disjoint%20congruence%20classes%20gcd%20greatest&rows=70',
'arxiv':'https://export.arxiv.org/api/query?search_query=all:%22disjoint%20congruence%20classes%22&max_results=100',
'vix':'https://ai.vixra.org/numth/',
'aix':'https://aixiv.online/',
'ep':'https://www.erdosproblems.com/202','epwiki':'https://erdosproblems.ai/wiki/library/covering_systems',
'epforum':'https://www.erdosproblems.com/forum/thread/202','solved':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics',
'cor':'https://api.openalex.org/works?search=disjoint%20residue%20classes%20Sun%20gcd&per_page=70',
'fo':'https://arxiv.org/abs/2607.24655'}
d=['10.48550/arXiv.'+i for i in ['math/0501451','math/0604347']]
for i,k in enumerate(d):
 api['ss'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/DOI:'+k+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 api['oa'+str(i)]='https://api.openalex.org/works/https://doi.org/'+k
 api['oc'+str(i)]='https://api.opencitations.net/index/v2/citations/doi:'+k
for i,k in enumerate(['"disjoint congruence classes"','"Sun" AND "disjoint congruence"','"pairwise disjoint" AND "moduli" AND "gcd"','"congruence classes" AND "large gcd"','"Fornal" AND "residue classes"','"0604347" AND "Sun"','"disjoint progressions" AND "gcd"','"harmonic tuple" AND "gcd"','"disjoint arithmetic progressions" AND "Sun"','"disjoint residue" AND "counterexample"','"large gcd" AND "classes"','"Sun" AND "arithmetic progressions" AND "disjoint"']):
 api['dc'+str(i)]='https://api.datacite.org/dois?query='+u(k)+'&page%5Bsize%5D=100'
for i,k in enumerate(['disjoint congruence classes','disjoint progressions','large gcd','Fornal','2607.24655','0604347','disjoint arithmetic progressions']):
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
