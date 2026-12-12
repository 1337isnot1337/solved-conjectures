from setup7 import *
from itertools import product
from joint_transfers import supports
from cut_transfer import rooted
import numpy as np
import warnings
warnings.filterwarnings("ignore")
@cache
def pattern(n,over):
 t=(n-7)//3;k=n//2
 m=(over,3-over,3-over,1+over)
 def cell(a,l):
  return comb(a,l)*W((a-l)//3)
 denom=W(t)*comb(n,7)*factorial(7)//prod(factorial(i) for i in m)
 rows={}
 for i in product(range(t+1),repeat=3):
  if sum(i)>t:continue
  idx=(*i,t-sum(i))
  sizes=tuple(a+3*j for a,j in zip(m,idx))
  key=sizes[0]+sizes[1],sizes[0]+sizes[2],sizes[0]
  assert key not in rows
  coeff=prod(cell(a,l)for a,l in zip(sizes,m))/denom
  same=0
  if sum(a%2 for a in sizes)==1 and all(a==0 or l for a,l in zip(sizes,m)):
   same=factorial(k)//prod(factorial(a//2)for a in sizes)
  rows[key]=(idx,coeff,same)
 return rows
@cache
def matrices(n):
 types=list(rooted((n+1)//2))
 main=sorted(set((s,h,i,j)for T in types for (s,h,i,j,l) in supports(T) if (2*s-i)%3==0 and 3<=2*s-i<=n-4))
 X=np.zeros((len(types),len(main)))
 K={p:i for i,p in enumerate(main)}
 for i,t in enumerate(types):
  for (s,h,a,b,_),mult in supports(t).items():
   if (s,h,a,b)in K:X[i,K[s,h,a,b]]+=mult
 return types,main,X
@cache
def coeffs(n,l):
 data=pattern(n,l)
 types,Y,X=matrices(n)
 ind={p:i for i,p in enumerate(data)}
 B=np.zeros((len(Y),len(ind)))
 for a0,(s,h,alpha,mate) in enumerate(Y):
  a=2*s-alpha
  inner=h-(alpha+mate==2)
  across=2*(s-h)-(alpha+mate==1)
  outer=(n+1)//2-2*s+h-(alpha+mate==0)
  assert min(inner,across,outer)>=0
  for b in range(3,n-3,3):
   for u in range(min(b//2,inner)+1):
    for v in range(max(0,b//2-u-outer),min(across,b//2-u)+1):
     w=b//2-u-v
     I=2*u+v+(b%2)*mate
     if (a,b,I) not in ind:continue
     B[a0,ind[a,b,I]]+=comb(inner,u)*comb(across,v)*comb(outer,w)
 R=X@B
 return R,np.array([t for k,c,t in data.values()]),np.array([c for k,c,t in data.values()]),[k for k,c,t in data.values()],np.array([t[0]==2 for t in types])
def pair(n,l,m,caps,verbose=False):
 R,A,C,idx,sq=coeffs(n,l)
 W=n*(n-1)//2
 vals=C*np.array([prod(caps[i]for i in k)for k in idx])
 X=n*(n-1)*(R@vals)
 s=n*(A@vals)
 h=max(X[sq]);k=max(X[~sq])
 p=(W-m+((W-m)//2 if h>k else max(0,W-2*m)))/W
 if verbose:
  print('classes',l,len(C),'same',s,'root',h,'normal',k,'root freq',p)
  for iss in (0,1):
   e=np.argmax(X+np.where(sq==iss,0.,-1e9))
   t=matrices(n)[0][e]
   acc=Counter()
   for (a,b,I),term in zip(pattern(n,l),R[e]*vals*n*(n-1)):
    j=a//3-1;i=b//3-1
    acc[tuple(sorted((min(j,(n-7)//3-j),min(i,(n-7)//3-i))))]+=term
   print('type',t,'top',[(j,round(x,5))for j,x in acc.most_common(7)])
 return float(h*p+k*(1-p)+s)
def long(n,m,d=0,x=None,verbose=False):
 from model import plane
 sys.path.insert(0,str(base/'../scale'))
 from failmeans import raw,conn
 t=(n-7)//3
 p,r,c=make(n,7,m,d,x)
 _,f0,_=make(n,0,m,d,x)
 total=0
 for j in range(3,t+1):
  size=3*j
  coef=n*comb(t,j)*df(size+(size%2))*df(n+1-size-(size%2))/df(n+1)
  v,w=rt(n,m,size),rt(n,m,n-size)
  cap=plane(f0[size],r[n-size],v,w,conn(j)/raw(j))
  total+=coef*cap
  if verbose:print('term',j,round(coef,5),round(cap,5),round(coef*cap,5))
 return p,total,[1.]+[max(f0[3*i].values())for i in range(1,t+1)]
def test(n,m,d=0,x=None,verbose=False):
 p,tot,caps=long(n,m,d,x,verbose)
 print('FRAME',n,m,d,x,'short',p,'cost',tot,'P7',p-tot,'caps',[round(v,3)for v in caps],flush=True)
 t=(n-7)//3
 for l in range(3):
  rates=[]
  for a in (0,1):
   v=[min(caps[i],(1-a*m/comb(n,3))**i)for i in range(t+1)]
   rates.append(round(pair(n,l,m,v,verbose and not a),6))
  print('pair',l,rates,'net',round(p-tot-rates[0],6),flush=True)
if __name__=='__main__':
 for arg in sys.argv[1:]:
  n,m=map(int,arg.split(','))
  test(n,m,verbose=m==666)

