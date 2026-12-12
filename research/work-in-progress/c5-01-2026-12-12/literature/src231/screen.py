import requests,json,re,subprocess,concurrent.futures,urllib.parse as up,sys
from pathlib import Path
from pypdf import PdfReader
u=up.quote
api={
'for.pdf':'https://arxiv.org/pdf/2607.24655',
'har.pdf':'https://arxiv.org/pdf/2608.15873',
'zh.pdf':'https://arxiv.org/pdf/0807.2207',
'sun.pdf':'https://maths.nju.edu.cn/~zwsun/Cover.pdf',
'sunmo':'https://mathoverflow.net/questions/316709/a-challenging-problem-on-disjoint-cosets',
'cross':'https://api.crossref.org/works?query.bibliographic=Sun%20disjoint%20cosets%20indices%20gcd%20harmonic%20tuples&rows=35',
'author':'https://maths.nju.edu.cn/~zwsun/',
'arxiv':'https://export.arxiv.org/api/query?search_query=all:%22disjoint%20cosets%22&max_results=100',
'omega':'https://trureturing.org/research','om':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md',
'disco':'https://mathdiscoveries.org','day':'https://erdosproblemaday.com',
'is':'https://isitsolved.com/claims/3772','oeis':'https://oeis.org/search?q=disjoint+residue+classes&fmt=json','wiki':'https://en.wikipedia.org/wiki/Covering_system',
'ep':'https://www.erdosproblems.com/search?search=disjoint+residue+classes'}
d=['10.48550/arXiv.'+i for i in ['2607.24655','2608.15873','0807.2207']]
for i,k in enumerate(d):
 api['ss'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/DOI:'+k+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 api['oa'+str(i)]='https://api.openalex.org/works/https://doi.org/'+k
 api['oc'+str(i)]='https://api.opencitations.net/index/v2/citations/doi:'+k
for i,k in enumerate(['"disjoint cosets"','"harmonic tuples" AND "cosets"','"disjoint residue classes"','"disjoint coset" AND "Sun"','"2607.24655"','"0807.2207"','"316709" AND "Sun"','"2608.15873"','"gcd" AND "cosets"','"20.99" AND "Kourovka"']):
 api['dc'+str(i)]='https://api.datacite.org/dois?query='+u(k)+'&page%5Bsize%5D=100'
for i,k in enumerate(['disjoint cosets','disjoint residue classes','harmonic tuples','Sun coset','disjoint coset','2607.24655']):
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
