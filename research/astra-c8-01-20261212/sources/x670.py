import os,requests,concurrent.futures,re,subprocess,json
from pathlib import Path
from bs4 import BeautifulSoup
p=Path(os.environ['d'])/'g670'
U={'r5':'https://hexagonmath.org/pdf/2612.00034v1','source':'https://assets.cambridge.org/97805216/07667/excerpt/9780521607667_excerpt.pdf','status':'https://www.erdosproblems.com/670','forum':'https://www.erdosproblems.com/forum/thread/670','wiki':'https://erdosproblems.ai/wiki/library/extremal_graph_theory/erdos_1997_some_unsolved_problems','note':'https://erdosproblemaday.com/report/670','aixiv670':'https://aixiv.online/problems/erdos-670','v':'https://api.datacite.org/dois?prefix=10.83295&query=separated%20distances','jsp':'https://api.github.com/repos/TheJustinSunPrize/awards/pulls/5650','gdf':'https://api.github.com/repos/google-deepmind/formal-conjectures/pulls/7919','ulam670':'https://www.ulam.ai/research/erdos670.pdf','author':'https://api.github.com/users/jjtripodo-lgtm/repos?per_page=100','repo4':'https://api.github.com/search/repositories?q=Erdos670+OR+erdos-670+OR+%22Erdos+670%22','gr':'https://api.github.com/search/issues?q=repo:1337isnot1337/solved-conjectures+%22separated+distances%22+OR+%22Erdos+670%22','zen':'https://api.datacite.org/dois?query=%22separated%20distances%22','oc':'https://api.opencitations.net/index/v2/citations/doi:10.1017/CBO9780511662034.004','wikiopen':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics'}
for i,ident in enumerate(['arXiv:2604.15305','DOI:10.1017/CBO9780511662034.004','DOI:10.1016/0012-365X(95)00208-E']):
 U['s2'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/'+ident+'/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
def get(item):
 tag,url=item
 try:
  f=p/tag
  if f.exists() and f.stat().st_size>1200:return
  a=requests.get(url,timeout=30);f.write_bytes(a.content)
  if a.content.startswith(b'%PDF'):subprocess.run(['pdftotext','-layout',str(f),str(f)+'.txt'])
  if 'html' in a.headers.get('Content-Type',''):(p/(tag+'.txt')).write_text(BeautifulSoup(a.content,'html.parser').get_text(' ',strip=True))
  print(tag,a.status_code,len(a.content),flush=True)
 except Exception as e:print(tag,str(e)[:75],flush=True)
with concurrent.futures.ThreadPoolExecutor(4) as ex:list(ex.map(get,U.items()))
