import requests,json,re
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
def work(y):
 i,r=y
 try:
  k=re.search(r'doi:(\S+)',r['citing'])[1]
  res=requests.get('https://api.crossref.org/works/'+k,timeout=20).json()['message']
  s=re.sub('<[^>]*>',' ',res.get('abstract',''))
  Path('oc'+str(i)).write_text(res['title'][0]+'\n'+s)
  print(k,res['title'][0],s[:70])
 except Exception as e:print(r['citing'],str(e)[:65])
with ThreadPoolExecutor(max_workers=3) as p:list(p.map(work,enumerate(json.load(open('oc')))))
