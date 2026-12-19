import os,requests,concurrent.futures,re,subprocess,json,urllib.parse
from pathlib import Path
from bs4 import BeautifulSoup
p=Path(os.environ['d'])/'p616'
doi='10.1016/0097-3165(91)90074-Q'
U={'status':'https://www.erdosproblems.com/616','forum':'https://www.erdosproblems.com/forum/thread/616','wiki':'https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0616','note':'https://erdosproblemaday.com/report/616','aixiv616':'https://aixiv.online/problems/erdos-616','v':'https://api.datacite.org/dois?prefix=10.83295&query=transversal','ulam616':'https://www.ulam.ai/research/erdos616.pdf','repo4':'https://api.github.com/search/repositories?q=Erdos616+OR+erdos-616+OR+%22Erdos+616%22','zen':'https://api.datacite.org/dois?query=%22local%20constraints%20ensuring%22','oc':'https://api.opencitations.net/index/v2/citations/doi:'+doi,'wikiopen':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','s2':'https://api.semanticscholar.org/graph/v1/paper/DOI:'+doi+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000','oa':'https://api.openalex.org/works/https://doi.org/'+doi,'source':'https://doi.org/'+doi,'publisher':'https://www.sciencedirect.com/science/article/pii/009731659190074Q/pdfft?isDTMRedir=true&download=true','formal':'https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/616.lean','paper':'https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0616/claims/1991_09_01_erdos_hajnal_tuza','cross0':'https://api.crossref.org/works/'+doi,'zstuza':'https://www.renyi.hu/~tuza/','tuza':'https://www.renyi.hu/conferences/erdos100/slides/tuza.pdf','erpubs':'https://www.renyi.hu/~p_erdos/Erdos.html','releases':'https://api.github.com/repos/LeeMarshall1113/ai-math-results/releases?per_page=100','left':'https://api.github.com/repos/lefttosolve2/open-math-agents/pulls/260752','ca':'https://cairn-commons.com/problems/erdos-616','sol':'https://raw.githubusercontent.com/neelsomani/gpt-erdos/main/data/solutions/616/candidate_solution.md','sci':'https://api.scinet.pub/f/e18b081e-6e0d-4664-a08e-3f2013f0897a'}
for r in ['the-omega-institute/trureturing','lefttosolve2/open-math-agents','google-deepmind/formal-conjectures','TheJustinSunPrize/awards','1337isnot1337/solved-conjectures','PrincipiaMathOrg/math-solutions']:
 for i,query in enumerate(['"Erdos 616" OR "Erdős 616" OR "erdos_616" OR "Erdos616" OR "problem 616"','"local constraints ensuring" OR "small representing sets" OR "local transversal"']):
  U['search'+r.split('/')[1]+str(i)]='https://api.github.com/search/issues?q='+urllib.parse.quote('repo:'+r+' '+query)+'&per_page=100'
def get(item):
 tag,url=item
 try:
  f=p/tag
  if f.exists() and f.stat().st_size>1200:return
  a=requests.get(url,timeout=24);f.write_bytes(a.content)
  if 'html' in a.headers.get('Content-Type',''):(p/(tag+'.txt')).write_text(BeautifulSoup(a.content,'html.parser').get_text(' ',strip=True))
  print(tag,a.status_code,len(a.content),flush=True)
  if a.content.startswith(b'%PDF'):
   import pymupdf
   (p/(tag+'.txt')).write_text('\n'.join(page.get_text() for page in pymupdf.open(f,filetype='pdf')))
  if tag=='oa' and a.ok:get(('cites','https://api.openalex.org/works?filter=cites:'+a.json()['id'].split('/')[-1]+'&per_page=200'))
 except Exception as e:print(tag,str(e)[:90],flush=True)
with concurrent.futures.ThreadPoolExecutor(3) as ex:list(ex.map(get,U.items()))
