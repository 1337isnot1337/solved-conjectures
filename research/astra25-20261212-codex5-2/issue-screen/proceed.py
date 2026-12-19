from pathlib import Path
import subprocess as sp, json,concurrent.futures as cf,sys,os
d=Path(__file__).parent
def get(n):
 f,link=n;a=[]
 if (d/(f+'.json')).exists():return
 for tries in range(12):
  p=sp.run(['gh','api','--paginate','repos/1337isnot1337/solved-conjectures/'+link+'&per_page=100&page='+str(1+len(a)//100)],capture_output=True,text=True)
  pos=p.stdout.strip();ok=False
  while pos:
   try: page,lenpage=json.JSONDecoder().raw_decode(pos)
   except:break
   if not isinstance(page,list):break
   a.extend(page);pos=pos[lenpage:].strip()
   (d/(f+'.cache')).write_text(json.dumps(a,ensure_ascii=False))
   if len(page)<100:ok=True
  print(f,len(a),p.returncode,p.stderr[:110],flush=True)
  if ok or (p.returncode==0 and len(a)>100):
   b={x['number']:x for x in a};(d/(f+'.json')).write_text(json.dumps(list(b.values()),ensure_ascii=False));return
 raise ValueError(f)
with cf.ThreadPoolExecutor(2) as e:list(e.map(get,[('open','issues?state=open'),('prs','pulls?state=open'),('closed','issues?state=closed')]))
