# Numerical test of the inequalities in PROOF.md on small vertex spines.
# Usage: python3 test.py SEED m,d[,k] [m,d[,k] ...]   (needs numpy; k = number of vertices tried in the thinning step)
# Output: size of the spine, left side of (1), right side of (1), bound of Theorem 1.
# When both sides of (1) are 0, the smoothed function stays at or below 1/2 and only (c) and the bound are tested.
import numpy as np, itertools, math, sys
rng=np.random.default_rng(int(sys.argv[1])); w=2/3
def run(m,d,S):
    V=list(itertools.product(range(m),repeat=d)); R=2
    seen={}; D=[]; ok=True
    for v in V:
        if S[v] or v in seen: continue
        seen[v]=v; st=[v]
        while st:
            x=st.pop(); D.append(x)
            for i in range(d):
                for s in(1,-1):
                    y=list(x); y[i]+=s; y=tuple(y); q=tuple(c%m for c in y)
                    if S[q]: continue
                    if q in seen:
                        if seen[q]!=y: return None
                    else: seen[q]=y; st.append(y)
    D=np.array(D); lo=D.min(0)-60; shape=tuple(D.max(0)-lo+61)
    f=np.zeros(shape); f[tuple((D-lo).T)]=1
    def sm(a,ax,per):
        n=a.shape[ax]; k=np.arange(n); dist=np.abs(k[:,None]-k[None])
        M=(1-w)/(1+w)*(sum(w**np.abs(k[:,None]-k[None]+j*n) for j in range(-40,41)) if per else w**dist)
        return np.moveaxis(np.tensordot(M,a,(1,ax)),0,ax)
    u=f; g=S.astype(float)
    for i in range(d): u=sm(u,i,0); g=sm(g,i,1)
    Mx=np.zeros(shape)
    for i in range(d):
        for s in(1,-1): Mx=np.maximum(Mx,np.roll(u,s,i))
    left=np.maximum(np.minimum(Mx,1)-np.maximum(u,.5),0).sum(); right=np.maximum(u-.5,0).sum()
    lam=(2*d+1)**(1/m)-1; n=S.sum(); l=math.log(2*d+1); th=l/(4+(10*d+2)*l/m)*m**(d-1)
    idx=np.indices(shape); pr=tuple((idx[i]+lo[i])%m for i in range(d))
    c=(np.maximum(Mx-u,0)<=g[pr]+1e-9).all()
    assert abs(g.sum()-n)<1e-6 and c and left<=2*n+1e-9 and left>=lam*right-1e-9 and n>=th, (m,d,n,left,right)
    return tuple(round(float(t),3) for t in (n,left,lam*right,th))
def cube(m,d):
    S=np.zeros((m,)*d,bool)
    for i in range(d): S[(slice(None),)*i+(0,)]=1
    return S
for m,d,k in [(tuple(map(int,a.split(",")))+(60,))[:3] for a in sys.argv[2:]]:
    S=cube(m,d); print(m,d,'walls',run(m,d,S),flush=True)
    pts=[tuple(p) for p in np.argwhere(S)]; rng.shuffle(pts)
    P=S|(rng.random(S.shape)<.05); print(m,d,'walls+noise',run(m,d,P),flush=True)
    for p in list(map(tuple,np.argwhere(P)))[:: max(1,P.sum()//k)]:
        P[p]=0
        if run(m,d,P) is None: P[p]=1
    print(m,d,'thinned',run(m,d,P),flush=True)
print('ok')
