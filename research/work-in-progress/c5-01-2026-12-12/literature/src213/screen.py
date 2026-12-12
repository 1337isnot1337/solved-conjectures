import requests,json,re,subprocess,concurrent.futures,urllib.parse as up,sys
from pathlib import Path
from pypdf import PdfReader
u=up.quote
api={
'ma.pdf':'https://zenodo.org/records/24859135/files/Audenaert_two_rows.pdf',
'aud.pdf':'https://arxiv.org/pdf/math/0702186v2',
'z26.pdf':'https://arxiv.org/pdf/2611.00459',
'z24.pdf':'https://arxiv.org/pdf/2410.21961',
'neg.pdf':'https://arxiv.org/pdf/2608.28897',
'new_ma':'https://api.datacite.org/dois/10.5281/zenodo.24859134',
'aix':'https://aixiv.online/problems/audenaerts-conjecture',
'cross':'https://api.crossref.org/works?query.bibliographic=Audenaert%20norm%20compression%20inequality%20partitioned%20block&rows=35',
'author':'https://pure.royalholloway.ac.uk/en/persons/koenraad-audenaert',
'arxiv':'https://export.arxiv.org/api/query?search_query=all:%22norm%20compression%22&max_results=100',
'doi':'https://doi.org/10.1016/j.laa.2007.08.007',
'omega':'https://trureturing.org/research/13686','om':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md',
'disco':'https://mathdiscoveries.org','day':'https://erdosproblemaday.com',
'nla':'https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/main/matrix-inequalities-and-norms/MI-01/problem.tex'}
d=['10.1016/j.laa.2007.08.007','10.48550/arXiv.math/0702186','10.48550/arXiv.2410.21961','10.48550/arXiv.2611.00459','10.5281/zenodo.24859135']
for i,k in enumerate(d):
 api['ss'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/DOI:'+k+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
 api['oa'+str(i)]='https://api.openalex.org/works/https://doi.org/'+k
 api['oc'+str(i)]='https://api.opencitations.net/index/v2/citations/doi:'+k
for i,k in enumerate(['"norm compression"','"Audenaert" AND "Schatten"','"Audenaert" AND "block"','"two-row Schatten"','"partitioned block matrices"','"0702186"','"10.1016/j.laa.2007.08.007"','creators.name:Ma AND titles.title:Audenaert','"norm-compression"','"Schatten" AND "compression"']):
 api['dc'+str(i)]='https://api.datacite.org/dois?query='+u(k)+'&page%5Bsize%5D=100'
for i,k in enumerate(['Audenaert','norm compression','Schatten','Ma, Yicen','block matrices','partitioned block matrices']):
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
