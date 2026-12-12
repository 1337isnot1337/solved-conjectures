import pickle, numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
import os,warnings
from itertools import combinations_with_replacement as cwr
from functools import lru_cache
p=float(os.getenv('P','.29'));m=.08
out=pickle.load(open('xy23data','rb'))
def basis(deg=8):
 single=[(i,j) for i in range(deg-2) for j in range(0,deg-2-i,2)]
 pairs=[]
 for r in range(2,deg-3):
  for c in cwr(range(4),r):
   i,j,k,l=[c.count(d) for d in range(4)]
   if (j+l)%2 or (i,j)<(k,l) or (k+l)==0:continue
   pairs.append((i,j,k,l))
 return single,pairs
def normalize(s,d,t,u):
 a=1.-t;b=1.-s
 al=a/(a+b);be=b/(a+b);h=al*b
 return al,be,h
def lift(s,d,t,u,deg=8):
 alpha,beta,h=normalize(s,d,t,u)
 single,pairs=basis(deg)
 F=lambda i,j:s**i*d**j
 G=lambda k,l:t**k*u**l
 return np.array([alpha*F(i,j)+beta*G(i,j) for i,j in single]+[h*(F(i,j)*G(k,l)+F(k,l)*G(i,j)) for i,j,k,l in pairs])
def score(s,d,t,u,cut):
 alpha,beta,h=normalize(s,d,t,u)
 if not callable(cut):cut=lambda s,d,n=cut:np.clip(d/n,-1.,1.)
 z,w=cut(s,d),cut(t,u)
 return alpha*d*z+beta*u*w-h*z*w
@lru_cache(None)
def assemble(p):
 # integrals without division by edge density, reg p.
 def g(k,b=False):return out[b,k]/p**(len(k)+b)
 single,pairs=basis()
 return np.stack([g((0,)*i+(1,)*j) for i,j in single]+[g((0,)*i+(1,)*j+(2,)*k+(3,)*l,True) for i,j,k,l in pairs])
def C4():
 # xy edge, terminal z in D, s=attachment. integral over z = d_x^2+d_y^2-2K3(x,y).
 # K3 = p^3 - p * int(s)/2 on average over root edges.
 return p*p*out[False,()]/(1-2*p) -out[False,(0,)]/2
def cap(p):
 return ((p/2-m)*out[False,()]/(1-2*p)-C4())/p
@lru_cache(3)
def columns(n=17):
 ss,dd,tt,uu=np.indices([n+1,n+1,n,2*n+1],dtype=np.int16).reshape(4,-1);uu-=n
 ok=(dd<=ss)&(tt<=ss)&(abs(uu)<=tt)&((ss+tt+abs(dd+uu))<=2*n)
 ok&=((dd!=0)|(uu>=0))&((tt!=ss)|(dd>=abs(uu)))
 ok&=((ss<n)|(tt==0))
 return np.asarray([x[ok].astype(float)/n for x in (ss,dd,tt,uu)])
def prices(Z,C,R=1e4):
 # maximize Z.T dual subject to A.T dual<=C
 A=lift(*Z)
 return linprog(-R,A_ub=A.T,b_ub=C,bounds=(-1e3,1e3),method='highs-ds',options={'threads':1})
def row(p,x,cut=.12,n=19):
 F=assemble(p)
 z=columns(n)
 y=prices(z,score(*z,cut),F@x)
 if not y.success:raise ValueError(y.message)
 return y.x@F-cap(p),y.x
if __name__=='__main__':
 import sys,time
 t=time.process_time()
 x=np.load('wide29.npy')[-410:];F=assemble(p)
 print(basis(),F.shape,cap(p)@x)
 for n in [10,14,18,20,25]:
  r,y=row(p,x,.12,n)
  print(n,columns(n).shape,round(r@x,8),round((r@x+cap(p)@x),8),np.max(abs(y)),time.process_time()-t,flush=True)
 print(y)

