"""Exact finite-modulus replication of selected p-adic Gram lifts."""
import numpy as np
from math import isqrt

rng = np.random.default_rng(723)
def invmat(M,p):
    n=len(M)
    R=np.column_stack((M.copy()%p,np.eye(n,dtype=np.int64)))
    for j in range(n):
        i=j+int(np.argmax(R[j:,j]!=0))
        assert R[i,j]
        R[[i,j]] = R[[j,i]]
        R[j]=(R[j]*pow(int(R[j,j]),-1,p))%p
        u=R[:,j].copy()
        u[j]=0
        R=(R-u[:,None]*R[j,:])%p
    return R[:,n:]

def split(F,p):
    """Hyperbolic basis modulo p of Q(x)=x^T F x/2, F even diagonal."""
    U=np.eye(len(F),dtype=np.int64)
    cols=[]
    while (d:=U.shape[1]):
        U%=p
        B=U.T@F@U
        for _ in range(200):
            e=rng.integers(0,p,d)
            if e.any() and (e@B@e//2)%p==0:break
        else:raise ValueError("no isotropic vector obtained")
        assert np.any((e@B)%p), (p,d,e,B.shape)
        i=int(np.argmax((e@B)%p!=0))
        f=np.zeros(d,dtype=np.int64)
        f[i]=pow(int(e@B[:,i])%p,-1,p)
        f=(f-(f@B@f//2)*e)%p
        assert e@B@f%p==1 and (f@B@f//2)%p==0
        cols.extend((U@e%p,U@f%p))
        E=np.vstack((f@B,e@B))%p
        a=int(np.argmax(e!=0))
        b=int(np.argmax((e[a]*f-f[a]*e)%p!=0))
        assert a!=b
        keep=[j for j in range(d) if j not in (a,b)]
        U=(U[:,keep]-(U@e)[:,None]*E[0,keep]-(U@f)[:,None]*E[1,keep])%p
    return np.column_stack(cols)

def lift(F,K,S,p,depth):
    """S^T F S=K as quadratic forms, with q saved via doubled polar matrix."""
    Finv=invmat(F,p)
    step=p
    for j in range(1,depth):
        D=K-S.T@F@S
        mask=np.triu_indices(len(F),1)
        div=2*step
        assert not np.any(D.diagonal()%div) and not np.any(D[mask]%step)
        R=np.diag((D.diagonal()//div)%p)
        R[mask]=D[mask]//step%p
        X=(invmat(S,p).T @ R)%p
        S=(S+step*((Finv@X)%p))%(step*p)
        step*=p
    return S

def trial(n,p,depth):
    v=n*n+n+1
    d=v-1
    mod=p**depth
    eye=np.eye(v,dtype=np.int64)
    J=np.ones((v,v),dtype=np.int64)
    k=n+1
    if v%p==0:
        s=next(x for x in range(mod) if (x*x-n)%mod==0 and (x-k)%p==0)
        A=(s*eye+pow(k+s,-1,mod)*J)%mod
    else:
        a=0;u=n
        while u%p==0:a+=1;u//=p
        F=np.eye(d,dtype=np.int64)+np.ones((d,d),dtype=np.int64)
        if a%2:
            K=np.kron(np.eye(d//2,dtype=np.int64),[[0,1],[1,0]])
            S=lift(F,K,split(F,p),p,depth)
            sinv=invmat(S,p)
            step=p
            for j in range(1,depth):
                sinv=(sinv@(2*np.eye(d,dtype=np.int64)-S@sinv))%(step*p)
                step*=p
            M=np.tile([n,1],d//2)
            T=((S*M)@sinv)%mod
        elif p==2:
            T=(p**(a//2)*lift(F,u*F,np.eye(d,dtype=np.int64),p,depth))%mod
        else:
            raise ValueError("this test only implements the target branches")
        W=(eye-J*pow(v,-1,mod))%mod
        U=np.vstack((T,-T.sum(axis=0)))%mod
        A=(U@W[:-1]+k*pow(v,-1,mod)*J)%mod
    goal=(n*eye+J)%mod
    assert np.array_equal(A@A.T%mod,goal) and np.array_equal(A.T@A%mod,goal)
    assert np.all(A.sum(axis=0)%mod==k%mod) and np.all(A.sum(axis=1)%mod==k%mod)
    print(f'n={n}: both Gram equations and both sums hold mod {p}^{depth}')

if __name__=='__main__':
    for args in [(3,2,5),(10,2,6),(10,5,4),(12,2,6),(12,3,5),(12,157,2),(18,2,5)]:
        trial(*args)
