import requests,subprocess,os,pathlib,json,time
from concurrent.futures import ThreadPoolExecutor
pp='lefttosolve2/open-math-agents'
ts=['114629','118724','83506','109594','171860','107804','164785','156379','256339']
def get(x):
 if x.startswith('repo'):
  cmd=['gh','search','repos',x[4:],'--limit','15','--json','fullName,description']
  filename=x.replace(' ','_')
 elif x=='925':
  cmd=['gh','api','repos/'+os.environ['R']+'/issues/925/comments?per_page=100'];filename='current925'
 else:
  cmd=['gh','api',f'repos/{pp}/pulls/{x}/files?per_page=100'];filename=x+'.json'
 p=subprocess.run(cmd,capture_output=True,timeout=40)
 if p.returncode:print(x,p.stderr.decode()[:90]);return
 pathlib.Path(filename).write_bytes(p.stdout);r=json.loads(p.stdout)
 if x=='925':print(x,r[-1]['created_at'],r[-1]['body'][:150]);return
 if x.startswith('repo'):print(x,[i['fullName'] for i in r]);return
 for i in r:
  if '813' in i['filename']:print(x,i['filename'][:135],len(i.get('patch','')))
with ThreadPoolExecutor(3) as p:list(p.map(get,ts+['repoerdos813','repo"Erdos 813"','repo"Moser spindle" Ramsey','925']))
