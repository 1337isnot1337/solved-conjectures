from orbit import *
from collections import defaultdict
import scipy.sparse as sp, scipy.linalg as la
def mat(w,n):
 S=sym(n)
 E=defaultdict(Counter);F=defaultdict(Counter)
 for ix,z in enumerate(w):
  for p,a,e in S:
   t=tuple(a[z[i]] for i in e)
   E[t[:-n+1],t[-n+1]][ix]+=1
   r=t[:(n-2)*(n-3)//2]
   if r[0] not in (0,3): continue
   U=t[len(r):len(r)+n-2];V=t[len(r)+n-2:-1]
   F[r,U,V][ix]+=1
 q=list(E)
 A=np.zeros((len(q),len(w)))
 for i,key in enumerate(q):
  for j,v in E[key].items():A[i,j]=v
 T=defaultdict(int)
 for i,(x,c) in enumerate(q):T[x]+=A[i]
 for i,(x,c) in enumerate(q):A[i]=6*A[i]-T[x]
 _,t,r=la.qr(A.T,pivoting=True,mode='economic')
 A=A[r[:np.count_nonzero(abs(t.diagonal())>1e-7)]]
 H={}
 for r in {r for r,U,V in F}:
  L={v:i for i,v in enumerate(sorted({U for rr,U,V in F if r==rr}))}
  k=len(L)
  Y=np.zeros((k*k,len(w)))
  for (s,U,V),v in F.items():
   if s==r:
    for i,c in v.items():Y[L[U]*k+L[V],i]=c
  M=Y.sum(axis=2) if False else Y.reshape((k,k,-1)).sum(axis=2)
  e,b=la.eigh(M)
  Q=b[:,e>1e-8]
  if min(e)<-1e-8:Q=np.eye(k)
  H[r]=(Q.T@Y.reshape(k,k,-1).transpose(2,0,1)@Q)
  print('PSD',r,k,Q.shape,e[:6],flush=True)
 return A,H
if __name__=='__main__':
 w=orbits(4);A,H=mat(w,4)
 import cvxpy as cp
 x=cp.Variable(len(w),nonneg=True); y=cp.Variable()
 need=np.array([twin(z,4) for z in w])
 con=[cp.sum(x)==1,A@x==0,x[need]>=y]
 p=cp.Problem(cp.Maximize(y),con)
 print('lp',A.shape,p.solve(solver='HIGHS',highs_options={'threads':1}), flush=True)
 for r,h in H.items():
  k=h.shape[1]
  con.append(cp.reshape(h.reshape(len(w),-1).T@x,(k,k),order='C')>>0)
 print('solve',flush=True)
 p=cp.Problem(cp.Maximize(y),con)
 print('sdp',p.solve(solver='CLARABEL'),p.status,flush=True)
 print('zeros',sum(x.value<1e-8),[w[i]for i,u in enumerate(x.value) if u<1e-8 and need[i]][:13])
 np.save('four_opt',x.value)
