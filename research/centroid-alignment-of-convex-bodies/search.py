"""Random search for families with small efficiency (PROOF.md, Section 8). It proves nothing.

usage: search.py n m k seed seconds
Minimises vol(intersection of A_i - c(A_i)) / vol(intersection of A_i) over m polytopes in R^n that are
convex hulls of k points, by the CMA evolution strategy. Every value is an upper bound for c_{n,m}
up to rounding errors.
"""
import sys, time, numpy as np
from scipy.spatial import ConvexHull, HalfspaceIntersection, Delaunay
from math import factorial
n,m,k,seed,T=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),float(sys.argv[5])
rng=np.random.default_rng(seed)
def hull(P):
    h=ConvexHull(P); o=P.mean(0); v=np.abs(np.linalg.det(P[h.simplices]-o)); 
    c=((P[h.simplices].sum(1)+o)/(n+1)*v[:,None]).sum(0)/v.sum()
    return h.equations,c
def vol(E):
    if (E[:,-1]>-1e-9).any(): return None
    D=-E[:,:-1]/E[:,-1:]          # polar points
    hp=ConvexHull(D); V=hp.equations[:,:-1]/-hp.equations[:,-1:]
    if (hp.equations[:,-1]>-1e-12).any(): return None
    return ConvexHull(V).volume
def ratio(x):
    X=x.reshape(m,k,n); Es=[];Ls=[]
    try:
        for P in X:
            E,c=hull(P); Es.append(E); L=E.copy(); L[:,-1]+=E[:,:-1]@c; Ls.append(L)
        a=vol(np.vstack(Es)); b=vol(np.vstack(Ls))
        if a is None or b is None: return 9.
        return b/a
    except Exception: return 9.
def cma(x0,s,tend):
    N=x0.size; lam=int(4+3*np.log(N))*2; mu=lam//2; w=np.log(mu+.5)-np.log(np.arange(1,mu+1)); w/=w.sum(); me=1/(w**2).sum()
    cc=(4+me/N)/(N+4+2*me/N); cs=(me+2)/(N+me+5); c1=2/((N+1.3)**2+me); cm=min(1-c1,2*(me-2+1/me)/((N+2)**2+me)); ds=1+2*max(0,np.sqrt((me-1)/(N+1))-1)+cs
    pc=np.zeros(N);ps=np.zeros(N);C=np.eye(N);B=np.eye(N);D=np.ones(N);chi=np.sqrt(N)*(1-1/(4*N)+1/(21*N*N)); x=x0.copy(); best=(9,None); g=0; last=0
    while time.time()<tend:
        Z=rng.standard_normal((lam,N)); Y=Z*D@B.T; X=x+s*Y; f=np.array([ratio(z) for z in X]); o=np.argsort(f)
        if f[o[0]]<best[0]-1e-7: best=(f[o[0]],X[o[0]].copy()); last=g
        y=w@Y[o[:mu]]; x=x+s*y; ps=(1-cs)*ps+np.sqrt(cs*(2-cs)*me)*(B@((B.T@y)/D)); hs=np.linalg.norm(ps)/np.sqrt(1-(1-cs)**(2*(g+1)))<(1.4+2/(N+1))*chi
        pc=(1-cc)*pc+hs*np.sqrt(cc*(2-cc)*me)*y; C=(1-c1-cm)*C+c1*np.outer(pc,pc)+cm*(Y[o[:mu]].T*w)@Y[o[:mu]]; s*=np.exp(cs/ds*(np.linalg.norm(ps)/chi-1)); g+=1
        if g%5==0:
            C=(C+C.T)/2; d,B=np.linalg.eigh(C); D=np.sqrt(np.maximum(d,1e-20))
        if s*D.max()<1e-8 or g-last>400: break
    return best,g
t0=time.time(); res=[]
while time.time()-t0<T:
    b,g=cma(rng.standard_normal(m*k*n)*1.5,.5,t0+T); res.append((b[0],g)); 
print(n,m,k,seed,'best %.5f'%min(r[0] for r in res),[ (round(r[0],4),r[1]) for r in res])
