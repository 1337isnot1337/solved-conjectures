from concurrent.futures import ThreadPoolExecutor
import requests,os,sys,subprocess,json,threading,re,time
from urllib.parse import urlencode
from pathlib import Path
f=Path('ehs');f.mkdir(exist_ok=True)
urls={
'primary.pdf':'https://users.renyi.hu/~p_erdos/1982-11.pdf',
'erdos':'https://www.erdosproblems.com/75','forum':'https://www.erdosproblems.com/forum/thread/75',
'ulam.pdf':'https://www.ulam.ai/research/erdos75.pdf',
'report':'https://erdosproblemaday.com/report/75','aixiv':'https://aixiv.online/problems/erdos-75',
'wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics',
'openai':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md',
'formal':'https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/75.lean',
'teorth':'https://raw.githubusercontent.com/teorth/erdosproblems/main/data/problems.yaml',
'disco':'https://mathdiscoveries.org','omega':'https://trureturing.org/research','zbl':'https://zbmath.org/?q=ti%3A%22On+almost+bipartite+large+chromatic+graphs%22',
'oa':'https://api.openalex.org/works?search=On+almost+bipartite+large+chromatic+graphs&per_page=8',
'ss':'https://api.semanticscholar.org/graph/v1/paper/search?query=On%20almost%20bipartite%20large%20chromatic%20graphs&fields=title,externalIds,citationCount&limit=4',
'arxiv':'https://export.arxiv.org/api/query?search_query=all%3A%22uncountably+chromatic%22&sortBy=submittedDate&sortOrder=descending&max_results=50',
'st.pdf':'https://arxiv.org/pdf/2411.16465','lh.pdf':'https://arxiv.org/pdf/1902.08177',
'author':'https://www.renyi.hu/~p_erdos/','erd95.pdf':'https://users.renyi.hu/~p_erdos/1995-23.pdf'}
for q in ['"Erdős problem 75"','"uncountably chromatic"','"Hall ratio"','"almost bipartite large chromatic"','"uncountable chromatic number" "independent sets"','"Specker graph"','"Erdos 75"','"Erdős 75"','"Erdős" "independence ratio" "Szemerédi"','"chromatic" "finite subgraphs" "Hajnal"']:
 j=str(len([k for k in urls if k.startswith("dc")]))
 urls['dc'+j]='https://api.datacite.org/dois?'+urlencode({'query':q,'page[size]':50})
 if j in ['1','2','5','0','6','7']:
  urls['hx'+j]='https://hexagonmath.org/api/v1/works?'+urlencode({'q':q.strip('"'),'per_page':100})
  urls['pm'+j]='https://data.palomar-registry.org/api/v1/results?'+urlencode({'q':q.strip('"')})
  urls['oa'+j]='https://api.openalex.org/works?'+urlencode({'filter':'title.search:'+q.strip('"'),'per_page':50})
urls['val']='https://api.datacite.org/dois?'+urlencode({'query':'prefix:10.83295 AND chromatic','page[size]':50})
def get(k):
 p=f/k
 if p.exists() and 'new' not in sys.argv:return
 try:
  r=requests.get(urls[k],timeout=24);print(k,r.status_code,len(r.content),flush=True)
  if r.ok:
   p.write_bytes(r.content)
   if k.endswith('.pdf'):subprocess.run(['pdftotext','-layout',str(p),str(p.with_suffix('.txt'))],stderr=subprocess.DEVNULL)
 except Exception as e:print(k,str(e)[:80],flush=True)
if __name__=='__main__':
 (f/'sources.json').write_text(json.dumps(urls,indent=2))
 with ThreadPoolExecutor(6) as ex:list(ex.map(get,urls))
