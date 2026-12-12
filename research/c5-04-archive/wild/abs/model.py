from math import comb,prod
import math,os,sys,subprocess
from pathlib import Path
from fractions import Fraction as F
from functools import cache
import small_components
from check import connected
from singleton_cuts import covered_masses
import numpy as np
import scipy.optimize as opt
A=Path(os.environ['A'])
Fdir=Path(os.environ['f'])
base=Path('.').resolve()
def call(idx,cwd):
 return subprocess.check_output(list(map(str,idx)),cwd=cwd,text=True)
def prep(n,a,b):
 root=base/f'u{n}-{a}-{b}'
 root.mkdir(exist_ok=True)
 if (root/'done').exists():return root
 (root/'region-prices.txt').write_text((Fdir/'region-prices.txt').read_text().rstrip()+'\n'+(Fdir/'socket-region-prices.txt').read_text())
 for q in range(1,n+1):
  if q%3==2:continue
  c=call([base/'../order/avoid',n,1,q,'--design',a,b,q%3],root)
  (root/f'root-{q}.txt').write_text(c)
 (root/'done').touch()
 return root
def evaluate(root,n,a,b,d,e,x,y):
 file=root/f'box{a}_{b}_{d}_{e}_{x}_{y}'
 if not file.exists():file.write_text(call([base/'probe',n,a,b,d,e,x,y],root))
 data={};masses={}
 for row in file.read_text().splitlines():
  q,v,*p=map(int,row.split())
  if q:data.setdefault(q,{})[v]=p[0]/1e12
  else:masses[v]=(p[0]/1e12,p[1]/1e12)
 return masses,data
def mean(n,m,q):
 k=n//2
 w=n*k
 t=q//2
 p=lambda j:F(comb(t,j),comb(k,j))
 return F(((n-6)*m+w)*p(3)+(3*m-w)*p(2)+(q%2)*((3*m-w)*p(2)+w*p(1)),n)
def points(v,cap=1):
 pts=[]
 for i,c in v.items():
  y=min(cap,c)
  while len(pts)>=2:
   a,b=pts[-2]
   d,e=pts[-1]
   if (e-b)*(i-d)>(y-e)*(d-a):break
   pts.pop()
  pts.append((i,y))
 return pts
def plane(v,w,I,J,cap=1):
 x=points(v,cap)
 y=points(w)
 A=np.array([[1,i,j]for i,p in x for j,q in y])
 b=np.array([p*q for i,p in x for j,q in y])
 c=np.array([1,float(I),float(J)])
 res=opt.linprog(c,A_ub=-A,b_ub=-b,bounds=(None,None),options={'threads':1})
 if not res.success:print('error',c,x,y);res.check()
 return res.fun
def pp(t):return math.factorial(3*t)//(6**t*math.factorial(t))
def dbl(n):return prod(range(1,n,2))
def basecost(n,t,j):
 q=3*j
 z=q%2
 return F(n*comb(t,j)*dbl(q+z)*dbl(n-q+1-z),dbl(n+1))
def special(n):
 t=n//3
 if t==14:return F(comb(t,4)*comb(t-4,4)*dbl(12)**2*dbl(18),2*dbl(3*t))
 if t==12:return F(comb(t,4)*comb(t-4,4)*dbl(12)**3,6*dbl(3*t))
 return F(0)
def trial(n,m,d,x,a=None,b=None,verbose=0):
 if a is None:a=m
 if b is None:b=m
 root=prep(n,a,b)
 if isinstance(d,tuple):d,e=d
 else:e=d
 if isinstance(x,tuple):x,y=x
 else:y=x
 ms,D=evaluate(root,n,m,m,d,e,x,y)
 t=n//3
 z=ms[m][0];total=0;raw=0
 for j in range(3,t-1):
  u=3*j;v=n-u
  ins=connected(j,(1,) if u%2 else (),True)/dbl(u+u%2)
  w=mean(n,m,u);y0=mean(n,m,v)
  h=plane(D[u],D[v],w,y0,ins)
  c=float(basecost(n,t,j))
  if verbose:print('component',n,m,j,round(ins,4),'value',round(h,4),'side',round(c,4),'term',round(c*h,4),'ideal',round(c*ins,4))
  total+=c*h;raw+=c*ins
 cov,allx=covered_masses(n)
 excl=sum(float(mass*prod(min(F(1),F(3,3*i-2))for i in range(2,t-q//3)))*max(D[q].values())for q,mass in cov if t-q//3>=3)
 obj=z-.5*(total+excl+float(special(n)))-float(allx)
 print('eval',n,m,d,x,'short',round(z,5),round(ms[m][1],5),'charge',round(total,5),'blocked',round(excl,5),'raw',round(raw,5),'pr',round(obj,6),flush=True)
 return obj
if __name__=='__main__':
 n=int(sys.argv[1])
 for mi in sys.argv[2:]:
  m=int(mi);h=(n-6+3*(n//2-2))*m-(n//2-3)*comb(n,2)
  trial(n,m,0,(h+1)//2,verbose=1)

