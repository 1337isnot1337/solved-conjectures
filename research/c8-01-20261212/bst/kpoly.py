from kshape import *
import numpy as np
def table(K):
 X=compute(K)
 S=[q for q in parts(K)];S=[tuple(i for i in q if i>1) for q in S if (K-len(q))%2 or q.count(1)>=2]
 L=[l for l in X if l[0]>=len(l)]
 A=np.array([[X[l][q] for q in S]for l in L],dtype='float64')
 D=np.array([K-l[0] for l in L])
 H=np.array([X[l][()] for l in L])
 M=A/H[:,None]
 for u,x in [(1,1),(.999,1),(.995,1),(.99,1),(.95,.96),(.9,.91),(.666,.68)]:
  w=np.array([prod(u**k-((1-u)**k if k%2==0 else 0) for k in q) if (sum(q)-len(q))%2==0 else -prod(x**k+(1-x)**k for k in q)for q in S])
  T=M@w
  print(K,u,*[round(min(T[D==d]),4) for d in range(7)],round(min(T[D>=7]),4),flush=True)
if __name__=='__main__':
 for k in [18,20,22,24]:table(k)
