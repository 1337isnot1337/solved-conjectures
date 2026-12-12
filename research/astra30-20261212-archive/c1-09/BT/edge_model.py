from fam import *
import numpy as np,scipy.sparse as sp
from scipy.optimize import linprog
import warnings
warnings.filterwarnings('ignore')
orientations=[tuple(sorted(q^(63*f)for q,f in zip(Q,Y)))for Y in it.product((0,1),repeat=10)]
def ok(a,b,c,F):return len({a,b,c})<=2 or ((1<<a)|(1<<b)|(1<<c)) in F
def base(F,G,h):
 T=[(a,b) for a,b in it.product(C,repeat=2)if ok(a,b,h,F) and ok(a,b,h,G)]
 M=[(i,j,c) for j,(e,f)in enumerate(T)for i,(a,b)in enumerate(T[:j+1])for c in C if ok(a,e,c,F)and ok(b,f,c,G)]
 return T,M
def matrixLP(F,G,h,u=0,full=False):
 T,M=base(F,G,h)
 I=len(T);J=len(M);K=I+J
 row=[];col=[];val=[]
 def put(r,j,v):
  if v:row.append(r);col.append(j);val.append(v)
 bvec=np.zeros(12+18*I)
 for v in range(12):bvec[v]=1-int(v%6==h)*u
 for i,(a,b) in enumerate(T):
  put(a,i,1);put(6+b,i,1)
  for k,(x,y)in enumerate([(a,h),(b,h),(a,b)]):
   for v in C:put(12+18*i+6*k+v,i,-(1-u*((v==x)+(v==y))))
 for j,(s,t,c)in enumerate(M):
  for i,l in [(s,t),(t,s)]:
   for k,x in enumerate((*T[l],c)):put(12+18*i+6*k+x,I+j,1)
 A=sp.csc_matrix((val,(row,col)),shape=(len(bvec),K));cost=np.zeros(K)
 cost[:I]=[-(a!=b)for a,b in T]
 kw={'A_eq':A,'b_eq':bvec,'method':'highs-ds','options':{'threads':1}}
 return T,M,A,bvec,cost
