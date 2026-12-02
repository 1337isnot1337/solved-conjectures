from pathlib import Path
import json,requests,concurrent.futures
from bs4 import BeautifulSoup
p=Path('venues271'); jobs={}
for id in ['W1721981759','W2036535490','W2115732821','W1560135164','W4417447096']:
 jobs[id]=('https://api.openalex.org/works',dict(filter='cites:'+id,per_page=100))
for j,q in enumerate(['Stanley sequence','erdos 271']):
 jobs['palfix'+str(j)]=('https://data.palomar-registry.org/api/v1/results',dict(q=q))
for z in json.loads((p/'repo2').read_text())['items'][:3]:jobs['R'+z['owner']['login']]=('https://raw.githubusercontent.com/'+z['full_name']+'/'+z['default_branch']+'/README.md',{})
jobs['histfix']=('https://oeis.org/history/view',dict(seq='A005487'))
jobs['wiki2']=('https://en.wikipedia.org/w/index.php',dict(title='List_of_unsolved_problems_in_mathematics'))
def get(item):
 k,(u,params)=item;r=requests.get(u,params=params,timeout=18);(p/k).write_bytes(r.content);return k,r.status_code
print(list(concurrent.futures.ThreadPoolExecutor(5).map(get,jobs.items())))
