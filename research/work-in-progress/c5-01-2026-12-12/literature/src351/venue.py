import json,requests,concurrent.futures,urllib.parse as up
from pathlib import Path
api={'source':'https://iumj.s3-us-west-2.amazonaws.com/abstracts/16008_abs.pdf','ai':'https://aixiv.online/problems/permanental-dominance-conjecture','lavi':'https://yair-lavi.com/mincs-list/conjecture-42/', 'oa':'https://api.openalex.org/works?search=permanental%20dominance&per_page=50','ss':'https://api.semanticscholar.org/graph/v1/paper/search?query=permanental%20dominance&limit=50','arx':'https://export.arxiv.org/api/query?search_query=all:%22permanental%20dominance%22&max_results=50'}
for i,q in enumerate(['"permanental dominance"','"Lieb" AND "permanent"','"permanental-dominance"','"Lieb" AND "immanants"','"Permanental dominance conjecture"','"Lieb" AND "matrix functions"','"Lieb" AND "permanental"']):
 api['dc'+str(i)]='https://api.datacite.org/dois?query='+up.quote(q)+'&page%5Bsize%5D=100'
for i,q in enumerate(['permanental dominance','immanant','Lieb conjecture','imprimitive','generalized matrix functions','Minc 42']):
 api['hx'+str(i)]='https://hexagonmath.org/api/v1/works?per_page=100&q='+up.quote(q)
 api['pa'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+up.quote(q)
for k in ['25087062','25080811','25080256']:
 api['zen'+k]='https://zenodo.org/records/'+k
 api['doi'+k]='https://api.datacite.org/dois/10.5281/zenodo.'+k
def run(k):
 try:
  r=requests.get(api[k],timeout=20);Path(k).write_bytes(r.content);print(k,r.status_code,len(r.content),flush=True)
 except Exception as e: print(k,str(e)[:60])
with concurrent.futures.ThreadPoolExecutor(3) as ex:list(ex.map(run,api))
