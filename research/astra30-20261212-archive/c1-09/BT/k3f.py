from k4f import *
def linear(F,alpha,printv=False):
 a,b,c=np.indices((6,6,6)).reshape(3,-1)
 j=np.flatnonzero(good(F,a,b,c)&(a<=b))
 a,b,c=a[j],b[j],c[j];n=len(a)
 P=np.stack([a*6+b,b*6+a,a*6+c+36,b*6+c+36])
 B=sp.csc_matrix((np.ones(4*n),P.T.ravel(),4*np.arange(n+1)),shape=(72,n)).toarray()
 A=np.hstack((B,B.sum(axis=1,keepdims=True)))
 rhs=np.tile((np.ones((6,6))-alpha*np.eye(6)).ravel(),2)
 cost=np.zeros(n+1);cost[-1]=-1
 res=linprog(cost,A_eq=A,b_eq=rhs,method='highs-ds',options={'threads':1})
 return (-res.fun if res.success else -1)
if __name__=='__main__':
 for k,(F,u)in enumerate(orbits()):
  print(k,*[round(linear(F,r),6) for r in (0,1/104,.5)],flush=True)
