from setup7 import *
H=int(os.environ.get("HUB","9"))
R=comb(H,3)
from itertools import product
from joint_transfers import supports
from cut_transfer import rooted
import numpy as np
import warnings
warnings.filterwarnings("ignore")
@cache
def pattern(n,over):
 t=(n-H)//3;k=n//2
 m=(over,3-over,3-over,H-6+over) if over>=0 else (0,3,0,H-3) if over==-1 else (0,0,0,H)
 def cell(a,l):
  return comb(a,l)*W((a-l)//3)
 denom=W(t)*comb(n,H)*factorial(H)//prod(factorial(i) for i in m)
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
 main=sorted(set((s,h,i,j)for T in types for (s,h,i,j,l) in supports(T) if (2*s-i)%3==0 and 3<=2*s-i<=n-H+3))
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
  for b in range(3,n-H+4,3):
   for u in range(min(b//2,inner)+1):
    for v in range(max(0,b//2-u-outer),min(across,b//2-u)+1):
     w=b//2-u-v
     I=2*u+v+(b%2)*mate
     if (a,b,I) not in ind:continue
     B[a0,ind[a,b,I]]+=comb(inner,u)*comb(across,v)*comb(outer,w)
 R=X@B
 return R,np.array([t for k,c,t in data.values()]),np.array([c for k,c,t in data.values()]),[k for k,c,t in data.values()],np.array([t[0]==2 for t in types])
import pickle
def cov(n):
 q=base/f'mat{n}_{H}.pkl'
 if q.exists():return pickle.load(q.open('rb'))
 t=(n-H)//3
 mu=np.array([n*comb(t,j)*df(3*j+m+(3*j+m)%2)*df(n+1-3*j-m-(3*j+m)%2)/df(n+1)for m in (3,0)for j in range(int(m==0),t+1)])
 types=matrices(n)[0]
 sets=len(types)
 M=np.zeros((len(types),4,t+1,t+1))
 C=np.zeros((sets,len(mu),len(mu)))
 for l in range(-2,4):
  R,A,D,idx,sq=coeffs(n,l)
  k=comb(3,l)*comb(H-3,3-l)/comb(H,3) if l>=0 else 1
  Q=((n-1)*R+A)*n*D*k

  for f,(i,j,h,z)in enumerate(idx):
   left=(i+j)+(t if l==-2 else 0)
   right=(i+h)+(t if l<0 else 0)
   if (l==-2 and i+j==0) or (l<0 and i+h==0):continue
   if l>=0:M[:,l,left,right]+=Q[:,f]
   C[:,left,right]+=Q[:,f]
   if l==-1:C[:,right,left]+=Q[:,f]
 print('errors',np.max(abs(C-C.transpose(0,2,1))),np.min(np.linalg.eigvalsh(C-np.outer(mu,mu))))
 C=C-np.outer(mu,mu)
 pickle.dump((types,mu,C,M),q.open('wb'))
 return types,mu,C,M
def old(n):
 types,U,M,P=cov(n);t=(n-H)//3
 v=np.zeros(len(U));v[:t+1]=1
 d=1-U@v
 K=M[:,t+1:,t+1:]
 r=(M@v)[:,t+1:]
 mat=K+np.outer(U[t+1:],U[t+1:])
 mat=mat-pr(np.zeros_like(K)) if False else mat
 # minimize (G+2rx+xKx)/(d-u*x)^2 with x on failures
 ur=U[t+1:]
 print(n,H,U[:t+1].sum(),P.mean(axis=0),P.sum(axis=1).min(),P.sum(axis=1).max())
 for i in set([0,len(types)-1,types.index(((n+1)//2,)),next((j for j,T in enumerate(types) if T[0]==3 and max(T)<=3),0)]):
  A=np.vstack((v,np.eye(len(v))[t+1:]))
  b=np.r_[d,-ur]
  w=np.linalg.solve(A@M[i]@A.T,b);s=w/(b@w)
  print('UB',n,types[i],1/(1+b@w),'coeff',np.round(s,4),'offset',round(s@A@U,5))
  print('r',np.round(r[i],4),'u',np.round(ur,4))
def displayed(n):
 from block import I,E
 types,U,C,M=cov(n);t=(n-9)//3
 A=np.array([[float(u[0,I[0]==j][0])for j in range(4)]for u in E])
 for v in [types.index(((n+1)//2,)), next(i for i,p in enumerate(types)if p[0]==3 and max(p)<=3),0]:
  S=84**2*np.einsum('xy,yij->xij',A,M[v])
  print('type',types[v])
  for h,V in enumerate([C[v,:t+1,:t+1]*84,S[1]]):
   k=V.sum(axis=1)
   print('mu',np.round(U[:t+1]*84,4))
   print('e',h,V.sum(),'parts',np.round(k,4),'d',np.round(np.diag(V),4))
   print(np.round(V[:4,:4],5))
if __name__=='__main__':
 for x in sys.argv[1:]:displayed(int(x))

