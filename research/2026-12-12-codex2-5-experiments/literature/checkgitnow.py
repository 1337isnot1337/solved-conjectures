import os,sys,json,subprocess,requests,datetime
from pathlib import Path
a=Path(os.environ["WK"])/os.environ['ROOT']
a.mkdir(exist_ok=True)
s=requests.Session()
for key,words in json.loads(os.environ['QUERIES']).items():
 try:
  r=s.get('https://api.github.com/search/issues',params={'q':words,'per_page':100},timeout=75)
  if r.status_code!=200:
   print(key,r.status_code,r.text[:130]);continue
  x=r.json()
  print(key, x["total_count"], [(k['number'],k['title'][:64]) for k in x['items'][:8]])
  (a/key).write_text(json.dumps(x))
 except Exception as e: print(key,str(e)[:135])
