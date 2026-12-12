import requests,pathlib,json,sys,concurrent.futures as fu
def get(k):
 p=pathlib.Path('prior')/(k+'.md')
 if p.exists():return
 d=k.isdigit()
 idx='wave' if d else 'davis';names=open(idx+'.tree').read().splitlines()
 if d:
  n=[f for f in names if f.startswith('attempts/wave'+k+'-') and f.endswith('derivation.md')] or [f for f in names if f.startswith('attempts/wave'+k+'-') and f.endswith('README.md')]
 else:n=[f for f in names if f.endswith('/'+k+'.md')or f==k+'.md']
 if not n:print('no',k);return
 for j,name in enumerate(n[:7]):
  url='https://raw.githubusercontent.com/'+('YesterdaysLemon/conway-99-research/85e705cc6c2a14d123120c93a847e30aaab1789e/' if d else '1337isnot1337/conway-99/483b97d5f3799a25b64244ab7a628b11eacfd485/')+name
  try:
   a=requests.get(url,timeout=35)
   if a.ok:(p if j==0 else p.with_name(p.stem+'-'+str(j)+'.md')).write_bytes(a.content)
   else:print(k,a.status_code)
  except Exception as e:print(str(e)[:70])
with fu.ThreadPoolExecutor(max_workers=3) as ex:list(ex.map(get,sys.argv[1:]))
