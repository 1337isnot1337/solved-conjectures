from get81 import *
from pathlib import Path
import subprocess,resource
def optline(tag,fn,bud=500):
 lines=[s.split() for s in open(fn)if s.startswith(tag+' ')]
 assert len(lines)==1
 row=lines[0];N=int(row[1])+1
 eps=[.7,.4,.3,.2,.15,.1,.07,.05,.03,.02,.01,.005,.001,.0001]
 inp=''.join(' '.join([tag+'_'+str(i),row[1],str(N+e),str(bud),*row[4:]])+'\n'for i,e in enumerate(eps))
 y=subprocess.check_output(['./box'],input=inp,text=True)
 for s in y.splitlines():
  a=s.split()
  if a[1]=='OK':
   print('bestgrid',tag,eps[int(a[0].split('_')[-1])],flush=True)
   return a
def certify(a):
 n=int(a[0][:2])-1
 for D in (1000000,100000000,1000000000,10**11):
  v,d=asrow(a,D)
  assert len(v)==len(set(v))==n and min(v)>0
  try:w,t=exact(v,d,D,F(1,n+1))
  except AssertionError:continue
  assert w<F(1,n+1)
  assert covers(v,[F(x,D)for x in d],w)
  assert endpoints(v,d,D,F(1,n+1))==sum(v)
  print('certified',a[0],D,n,w,t,float(1/w),sum(v),[i for i,b in zip(v,d)if dist_at([i],[b],D,t)==w],flush=True)
  obj=dict(n=n,speeds=v,shift_den=D,shift_num=d,gamma=str(w),time=str(t))
  Path('cert').mkdir(exist_ok=True)
  p=Path('cert')/f'{n}.json'
  if not p.exists()or F(json.loads(p.read_text())['gamma'])>w:
   p.write_text(json.dumps(obj)+'\n')
  return
 raise ValueError(a[0])
if __name__=='__main__':
 for s in open(sys.argv[1]):
  a=s.split()
  if len(a)<3 or a[1]!='OK' or (len(sys.argv)>3 and a[0] not in sys.argv[3:]):continue
  if len(sys.argv)>2 and sys.argv[2]!='-':
   try:b=optline(a[0],sys.argv[2])
   except Exception as e:print(e);b=None
   if b:a=b
  certify(a)
