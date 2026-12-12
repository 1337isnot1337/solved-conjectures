from pathlib import Path
import urllib.parse as up,requests,concurrent.futures,json
queries=['Gyires permanent','doubly stochastic permanent','Poisson multinomial probability mean','stable polynomial covariance determinant','permanent small entries','Gram permanent','permanent spectral gap','Minc conjecture 20','entropy exact counts','permanent of Gram matrices']
api={}
for i,q in enumerate(queries):
 for svc,url in [('dc','https://api.datacite.org/dois?page%5Bsize%5D=50&query='),('hx','https://hexagonmath.org/api/v1/works?per_page=100&q='),('pa','https://data.palomar-registry.org/api/v1/results?q=')]:
  api[svc+str(i)]=url+up.quote(q)
def run(k):
 try:
  r=requests.get(api[k],timeout=20);Path(k).write_bytes(r.content);z=r.json()
  if k.startswith('dc'):
   t=[i['attributes']['titles'][0]['title'] for i in z['data']]
  else: t=[i.get('title','') for i in z.get('works',z.get('results',[]))]
  print(k,r.status_code,len(t),[s[:109] for s in t if 'permanent' in s.lower() or 'multinomial' in s.lower()][:5],flush=True)
 except Exception as e: print(k,str(e)[:60])
with concurrent.futures.ThreadPoolExecutor(3) as ex:list(ex.map(run,api))
