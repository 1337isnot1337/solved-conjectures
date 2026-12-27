# Finite sub-configuration of the recursive norm: checks separation, extension, convexity, unit vectors.
import numpy as np, itertools, sys
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 1)
lev=[]          # lev[n] = list of coordinate indices added at step n
X=[]            # base points as dicts
pairs=[]        # pairs[n] = list of (kind,i,j,coef vector,K,shift) used by norm n+1
def arr(d,m): 
    v=np.zeros(m); 
    for k,c in d.items(): v[k]=c
    return v
def dim(n): return sum(len(l) for l in lev[:n])
def norm(n,z):  # norm on X_n (coordinates 0..dim(n)-1)
    if n==0: return 0.0
    z=np.asarray(z,float)[:dim(n)]
    if not z.any(): return 0.0
    m=dim(n-1); u=norm(n-1,z[:m]); q=u*u+float(z[m:]@z[m:])
    L,K=pairs[n-1]; lam=np.abs(L@z) if len(K) else np.zeros(0)
    def Psi(r): return q/r**2+float(np.sum(K*np.maximum(lam/r-1,0)**2))
    lo=q**.5; hi=3.0001*lo
    for _ in range(60):
        mid=(lo+hi)/2
        if Psi(mid)<=1: hi=mid
        else: lo=mid
    return hi
def step(bases):
    n=len(lev); m=dim(n); new=list(range(m,m+len(bases))); M=m+len(bases)
    for b in bases: X.append(np.asarray(b,float))
    D=lambda i:(lambda v:(v.__setitem__(slice(0,len(X[i])),X[i]),v.__setitem__(i,v[i]+1),v)[2])(np.zeros(M))
    Ls=[];Ks=[]
    for j in new:
        xj=np.zeros(M); xj[:len(X[j])]=X[j]
        for i in range(M):
            if i==j or (i>=m and i>j): continue
            di,dj=D(i),D(j); diff=di-dj
            if i<m and xj[i]!=0:
                v=(di-xj)[:m]; nv=norm(n,v); s=min(1,nv-1); assert s>0
                f=np.zeros(M); h=1e-5
                for k in range(m):
                    e=np.zeros(m); e[k]=h; f[k]=(norm(n,v+e)-norm(n,v-e))/(2*h)
                lam=(1-s/4)*f; lam[j]=-(1-s/4)
            else:
                xi=np.zeros(M); xi[:len(X[i])]=X[i]
                y=xi-xj; k=int(np.argmax(np.abs(y))); assert y[k]!=0 and k not in(i,j)
                mu=.5*min(1,abs(y[k])); de=2/3*mu*mu
                lam=np.zeros(M); lam[k]=mu*np.sign(y[k]); lam[i]+=1-de; lam[j]-=1-de
            val=lam@diff; assert val>2,(i,j,val)
            Ls.append(lam); Ks.append((val/2-1)**-2)
    lev.append(new); pairs.append((np.array(Ls).reshape(len(Ls),M),np.array(Ks)))
def uncovered(n,x):
    return all(norm(n,np.concatenate([X[i],np.zeros(dim(n)-len(X[i]))])+np.eye(dim(n))[i]-x)>1+1e-4 for i in range(dim(n)))
step([np.zeros(0)])
step([np.array([a]) for a in(-.01,-.6,2.02,3.1)])
for cnt in (6,6):
    n=len(lev); m=dim(n); B=[]
    while len(B)<cnt:
        i=rng.integers(m); w=rng.normal(size=m)*(rng.random(m)<.6); 
        if not w.any(): continue
        w/=norm(n,w); c=np.concatenate([X[i],np.zeros(m-len(X[i]))])+np.eye(m)[i]
        x=c+w*(1+rng.choice([.003,.05,.4,1.5]))
        if uncovered(n,x): B.append(x)
    step(B)
N=len(lev); M=dim(N); E=np.eye(M)
D=[np.concatenate([X[i],np.zeros(M-len(X[i]))])+E[i] for i in range(M)]
print('dim',M,'min distance',min(norm(N,D[i]-D[j]) for i,j in itertools.combinations(range(M),2)))
print('unit vectors',max(abs(norm(N,E[i])-1) for i in range(M)))
bad=0;ext=0;worst=1
for _ in range(400):
    a,b=rng.normal(size=(2,M))*(rng.random((2,M))<.5)
    if not a.any() or not b.any(): continue
    a/=norm(N,a);b/=norm(N,b); t=norm(N,a+b); worst=min(worst,2-t)
    assert norm(N,a)>=np.linalg.norm(a)-1e-9
    m=dim(N-1); u=np.where(np.arange(M)<m,a,0); ext=max(ext,abs(norm(N,u)-norm(N-1,u[:m])))
print('min 2-|a+b| over random unit pairs',worst,' extension error',ext)
