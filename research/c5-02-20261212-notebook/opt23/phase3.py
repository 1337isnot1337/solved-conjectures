import numpy as np
from scipy.optimize import linprog
from functools import cache
import sys,warnings
warnings.filterwarnings("ignore")
@cache
def setup(q,lo,hi,layer):
 m=q//2+1
 i=np.arange(q);z=np.minimum(i,q-i)
 f=np.eye(m)[z];u=f.mean(0)
 T=np.arange(m)
 w=T/q
 F=np.cos(2*np.pi*w)
 G=-F*u
 S=(1.-2.*w)*u
 B=[u,-u,-S]
 f2=f[np.arange(m)*2%q]+f[:m]
 b=[hi,-lo,-.08]
 B.extend(f2);b.extend([1.]*m)
 if layer:
  # integer arc all intervals [i,k] self sums
  for a in range((q+3)//4,(q+2)//3):
   k=(q-1)//3
   v=f[a:k+1].sum(0)
   c=f[2*a:2*k+1].sum(0)
   B.append(2*v+c);b.append(2*(k-a+1))
  if layer>1:
   for a in range((q+4)//5,(q+3)//4):
    k=(q-1)//3
    B.append(2*f[a:k+1].sum(0)+f[2*a:2*k+1].sum(0));b.append(2*(k-a+1))
 return u,G,f,np.array(B),np.array(b)
def opt(q,d,s=.9,lo=.2486,hi=.3197,layer=0):
 u,g,f,B,b=setup(q,lo,hi,layer)
 V=f+np.roll(f,-d,axis=0)
 m=len(u)
 V=V[:(q-d)//2+1] if d==0 else V # swap by i->-d-i
 C=np.vstack([B,V])
 h=np.r_[b,np.ones(len(V))]
 r=linprog(s*u-g,A_ub=C,b_ub=h,bounds=[(0,0)]*d+[(0,1)]*(m-d),method='highs-ds',options={'threads':1})
 if not r.success:return -1.,0.,0.,0.
 return -r.fun,u@r.x,g@r.x,r.x
def test(q,s=.9,layer=0,step=1):
 t=[]
 for i in range(0,(q+3)//4+1,step):
  a,b,c,x=opt(q,i,s=s,layer=layer)
  t.append((a,b,c,i))
 return max(t)
if __name__=='__main__':
 for s in (.8,1.,.9):
  r=sorted([(*test(q,s,2),q)for q in range(2,48)],reverse=True)
  print('s',s,np.round(r[:11],5),flush=True)
  print('q180',np.round(test(180,s,2),5),flush=True)
