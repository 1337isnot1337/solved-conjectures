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
  if sum(a%2 for a in sizes)==1 :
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
def moment(n,pole=0,info=True):
 t=(n-7)//3
 N=comb(7,3)
 mu=np.array([n*comb(t,j)*df(3*(j+1)+(j+1)%2)*df(n+1-3*(j+1)-(j+1)%2)/df(n+1)for j in range(t+1)])
 sets=len(matrices(n)[0]); C=np.zeros((sets,t+1,t+1));K=[]
 for l in range(4):
  R,A,D,idx,sq=coeffs(n,l)
  k=comb(3,l)*comb(4,3-l)
  Q=((n-1)*R+A)*n*D*k/N
  C+=Q.reshape(sets,len(D))@(np.eye((t+1)**2)[[(i+j)*(t+1)+i+h for i,j,h,z in idx]]) if False else 0
  for f,(i,j,h,z)in enumerate(idx):C[:,i+j,i+h]+=Q[:,f]
  K.append(Q.sum(axis=1)*N/k)
 tot=mu.sum();M=C.sum(axis=(1,2))
 v=M-tot*tot
 if info:
  print(n,'mean',round(tot,6),'same & diff moments',[(round(float(min(x)),5),round(float(max(x)),5))for x in K],'var',v.min(),v.max())
  for ty in ((n+1>>1,),matrices(n)[0][np.argmax(v)],matrices(n)[0][np.argmin(v)]):
   i=matrices(n)[0].index(ty)
   print(ty,'moment',round(float(M[i]),5),'var',round(float(v[i]),5),'UB',round(float(v[i]/(v[i]+(1-tot)**2)),5))
 return mu,C
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):moment(n)

