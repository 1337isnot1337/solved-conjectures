import numpy as np, scipy.optimize as so, itertools as it
L=np.array(list(it.product(range(3),repeat=8)))
even,odd=(np.array([i for i in range(8) if i.bit_count()%2==p]) for p in (0,1))
pairs=[(i,j) for i in even for j in odd if i^j !=7]
links=[[i for i,(x,y) in enumerate(pairs) if (x & (1<<j))==b and (y & (1<<j))==b] for j in range(3) for b in (0,1<<j)]
rules={'P4':[(0,0),(1,0),(1,1)],'P4+2':[(0,0),(1,0),(1,1),(2,2)],'P5':[(0,0),(1,0),(1,1),(2,1)],'P6':[(0,0),(1,0),(1,1),(2,1),(2,2)],'C6':[(0,0),(1,0),(1,1),(2,1),(2,2),(0,2)]}
def test(rule,n=15):
 a=np.zeros((3,3),dtype=int)
 for x,y in rules[rule]:a[x,y]=1
 E=np.array([a[L[:,i],L[:,j]] for i,j in pairs]).T
 ok=np.max([E[:,f].sum(1) for f in links],axis=0)<=3
 obj=E[ok].sum(1)
 U=L[ok]
 T=U.shape[0]
 S=np.array(list(it.combinations_with_replacement(range(3),3)))
 V=np.array([(i,j,n-i-j) for i in range(n+1) for j in range(n-i+1)],float)
 def prob(a,b,c):
    return (1 if a==c else (3 if a==b or b==c else 6))*V[:,a]*(V[:,b]-(a==b))*(V[:,c]-(a==c)-(b==c))/(n*(n-1)*(n-2))
 distr=np.array([prob(*map(int,r)) for r in S]).T
 X=np.zeros((T,60))
 for i in range(8):
    N=np.sort(U[:,[i^1,i^2,i^4]],axis=1)
    for u,r in enumerate(S):
        rows=np.where((N==r).all(1))[0]
        X[rows,(3*(i.bit_count()%2)+U[rows,i])*10+u]+=1
 mat=np.vstack([np.column_stack((-X,-np.ones(T))),np.column_stack((np.kron(np.eye(6),distr),np.zeros(len(V)*6)))])
 b=np.r_[-obj,np.zeros(6*len(V))]
 ans=so.linprog(np.r_[np.zeros(60),1.],A_ub=mat,b_ub=b,bounds=(None,None),method="highs")
 print(rule,len(U),ans.success,ans.fun, ans.fun/12,flush=True)
 np.savez(rule+".npz",M=mat,b=b,x=ans.x)
if __name__=='__main__':
 for rule in rules:test(rule)
