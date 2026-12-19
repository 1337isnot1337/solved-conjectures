import os
os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np,itertools,sys
from math import pi
from collections import Counter
def mat(s):
 n=len(s)+2;T=np.eye(n-1)
 A=T[0];B=T[0]*0;v=[A,B];colors=[1,-1]
 for w,sig in zip(T[1:],s):
  if sig==1:A=B+w;v.append(A)
  else:B=A-w;v.append(B)
  colors.append(sig)
 v=np.array(v)
 C,opts=[],[]
 for i,j in itertools.combinations(range(n),2):
  c=v[i]-v[j]
  opts.append((i,j,colors[i]!=colors[j],np.sum(abs(c))))
  C.append(c)
 return np.array(C),np.array(opts),v
def H(C,x):
 w=C*np.exp(1j*np.r_[0,x])
 d=w.sum(axis=1)
 if min(abs(d))<1e-9:return None
 p=w/d[:,None];L=p.sum(axis=0)
 return -L.imag[1:],(p.T@p).real[1:,1:]-np.diag(L.real[1:]),L.real,abs(d)
def root(C,xx):
 x=xx.copy()
 for i in range(40):
  a=H(C,x)
  if a is None:return
  g,h,l,d=a
  e=g@g
  if e<1e-15:return x,h,l,d
  try:y=np.linalg.solve(h,-g)
  except Exception:return
  r=1.
  while r>=1/256:
   t=x+y*r;u=np.diff(np.r_[0,t])
   if min(u)>1e-6 and max(u)<1.38 and t[-1]<pi+.03:
    b=H(C,t)
    if b and b[0]@b[0]<e:break
   r*=.5
  if r<1/256:return
  x=t
def words(n):
 for s in itertools.product([-1,1],repeat=n-3):
  t=(1,)+s
  if len(set(t))<2 or t < tuple(t[-1]*x for x in t[::-1]):continue
  yield t
def run(n,m):
 time=0;sol=Counter();minpos=999;tally=Counter();worst=None
 for s in words(n):
  C,o,v=mat(s); k=n-2;time+=1
  ans=[]
  for j in range(m):
   x=pi*(n-2)/n
   r=np.ones(k) if j==0 else np.random.uniform(.7,1.3,k)
   if j>0:x*=np.random.uniform(.85,1.17)
   q=root(C,np.cumsum(x*r/r.sum()))
   if q is None:continue
   x,h,l,d=q
   if any(np.max(abs(x-a))<1e-5 for a in ans):continue
   ans.append(x)
   ok=max(d[o[:,-1]>1])<1+1e-8
   strict=max(d[o[:,-1]>1])<1-1e-7
   pos=min(l)>-1e-7
   eig=np.linalg.eigvalsh(h);imax=eig[-1]; pnum=sum(eig>1e-7)
   sol[ok,strict,pos,pnum]+=1
   if ok and pos and imax<minpos:
    minpos=imax
    worst=(''.join('+' if v==1 else '-' for v in s),x,np.round(l,3),np.round(eig,5),np.round(d[o[:,-1]>1],4).max(),np.round(np.prod((2*d)**2)/n**n,6))
 print(n,time,{''.join(str(int(b)) for b in k):v for k,v in sol.items()},'min',minpos,worst,flush=True)
if __name__=='__main__':
 np.random.seed(4325)
 for n in range(int(sys.argv[1]),int(sys.argv[2])+1):run(n,int(sys.argv[3]))
