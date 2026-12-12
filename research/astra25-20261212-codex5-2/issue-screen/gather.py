from pathlib import Path
import json, subprocess as sp, time, re, sys
d=Path(__file__).parent
def fetch(s):
 for attempt in range(6):
  p=sp.run(['gh','api','repos/1337isnot1337/solved-conjectures/'+s],text=True,capture_output=True)
  try:
   j=json.loads(p.stdout)
   if isinstance(j,list):return j
  except: pass
  print(attempt,s,p.stderr[:130],flush=True)
 raise ValueError(s)
for n,endpoint in [('open','issues?state=open'), ('prs','pulls?state=open'), ('closed','issues?state=closed')]:
 m={};p=0
 while True:
  p+=1; a=fetch(endpoint+'&per_page=100&page='+str(p))
  for x in a:m[x['number']]=x
  print(n,p,len(m),flush=True)
  if len(a)<100:break
 (d/(n+'.json')).write_text(json.dumps(list(m.values()),ensure_ascii=False))
