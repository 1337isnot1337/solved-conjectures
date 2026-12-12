from fit import *
import subprocess
def verifyrow(w,box,k,maxtime):
 try:
  r=subprocess.run([W/'mass','joint','9',*map(str,box),str(k+1)],cwd=w/'9',capture_output=True,text=True,timeout=maxtime)
 except subprocess.TimeoutExpired:
  return 'timeout'
 if r.returncode==1 and r.stderr.startswith('uncovered '):return r.stderr.strip()
 r.check_returncode()
 margin,cells,tests=map(int,r.stdout.split())
 assert margin>k and cells>0 and tests>0
 return (margin,cells,tests)
def probe(w,m,d,x):
 p=call([W/'mass','joint',9,m,m,d,d,x,x,1],w/'9').split()
 return int(p[0])
def solve(lo,hi,w,path,depth=0,d=0,e=None,x=0,y=300000,budget=90):
 if e is None:e=8925+3*(1275-lo)//2
 q=114*lo-28050
 e=min(e,8925+3*(1275-lo)//2,(y-(q+9)//10)//10,(2*y-q)//11)
 d=max(d,(x-(114*hi-28050)+9)//10)
 if d>e:return
 xa,ya=limits(lo,hi,d,e)
 x=max(xa,x);y=min(ya,y)
 if y<x:return
 box=(lo,hi,d,e,x,y)
 key=' '.join(map(str,box))
 if path.exists() and any(r.startswith(key+' ')for r in path.read_text().splitlines()):return
 k=score(*box,w,verbose=0,save=1)
 # quick point test in low corner
 if depth<6:
  xo=max(x,limits(hi,hi,d,d)[0])
  if xo<=min(y,limits(hi,hi,d,d)[1]) and d<=8925+3*(1275-hi)//2:
   p=probe(w,hi,d,xo)
   status=f'point {(p-k)/UNIT:.4f}' if p<=k else None
  else:status=None
 else:status=None
 if not status:status=verifyrow(w,box,k,budget)
 if type(status)==tuple:
  with path.open('a')as file:print(*box,k,*status,file=file)
  log('OK',key,round((status[0]-k)/UNIT,5),status[1:])
  return
 log('split',key,k,status)
 if depth>=15 or (d==e and lo==hi and x==y):
  with path.with_suffix('.fail').open('a')as file:print(*box,k,status,file=file)
  return
 v=[(hi-lo)*1600,(e-d)*9,y-x]
 a=v.index(max(v))
 mid=(box[2*a]+box[2*a+1])//2
 left=list(box);right=list(box);left[2*a+1]=mid;right[a*2]=mid+1
 for t in (left,right):
  solve(t[0],t[1],w,path,depth+1,*t[2:],budget)
if __name__=='__main__':
 for arg in sys.argv[1:]:
  m0,m1=map(int,arg.split('-'))
  w=fitdir(m0,m1)
  path=w/'cover'
  solve(m0,m1,w,path)
  log('finished',arg)

