"""Mechanical check of the recursion in Lemma 3 on square grids (contact graphs of unit discs).
Separators are circles, as in the planar proof of Lemma 2, but with the largest spacing that fits
instead of the wasteful constants. Verifies: change <=1 along edges, slab sizes (i), boundaries (ii)."""
import sys, math, numpy as np
from scipy.spatial import cKDTree
def separators(P, T):
    """P: integer points. Returns lam-order data: list of (theta) and radii of all points."""
    m=len(P)
    tree=cKDTree(P)
    # approximate smallest disc with m/8 centres: best of sampled centres
    rng=np.random.default_rng(1)
    c=P[rng.choice(m,size=min(m,200),replace=False)]+0.0
    k=max(1,math.ceil(m/8))
    d,_=tree.query(c,k=[k]); i=int(np.argmin(d[:,0])); r=d[i,0]; o=c[i]+np.array([0.013,0.027])
    rad=np.hypot(*(P-o).T)
    lo,hi=1.25*r,1.5*r
    th=np.linspace(lo,hi,T+2)[1:-1]
    if T>1 and th[1]-th[0]<=1.0: raise ValueError(f"grid too small: spacing {th[1]-th[0]:.2f}")
    return rad,th
def solve(P,ids,t,stats):
    g=np.ones(len(ids),dtype=np.int64)
    if t==0: return g
    m=len(ids); N=2**(t-1); Q=math.ceil((8/7)**t); T=2*N*Q
    rad,th=separators(P,T)
    # position: S_j -> 2j (|rad-th_j|<=1/2), P_j -> 2j+1
    idx=np.searchsorted(th,rad)              # th[idx-1]<rad<=th[idx]
    pos=2*idx+1
    for off in (idx-1,idx):
        ok=(off>=0)&(off<T); j=np.where(ok,off,0)
        hit=ok&(np.abs(rad-th[j])<=0.5); pos=np.where(hit,2*(j+1),pos)
    assert max((pos==1).sum(),0)<=m
    stats['bal']=max(stats['bal'],((pos>1).sum())/m,((pos<2*T+1).sum())/m)
    cnt=[((pos>=2*(2*N*q+1))&(pos<=2*(2*N*(q+1)))).sum() for q in range(Q)]
    q=int(np.argmin(cnt)); base=2*N*q       # R_j = S_{base+j}
    lam=np.where(pos%2==0,pos//2-1,pos//2)-base
    lam=np.clip(lam,0,2*N)
    A=pos<=2*(base+2*N); B=pos>=2*(base+1)
    gA=np.zeros(m,dtype=np.int64); gB=np.zeros(m,dtype=np.int64)
    gA[A]=solve(P[A],ids[A],t-1,stats); gB[B]=solve(P[B],ids[B],t-1,stats)
    stats['block']=max(stats['block'],cnt[q])
    left=lam<=N
    return np.where(left,np.maximum(gA,lam),N+np.minimum(gB,lam-N))
def run(a,b,t):
    X,Y=np.meshgrid(np.arange(a),np.arange(b),indexing='ij')
    P=np.stack([X.ravel(),Y.ravel()],1); m=a*b
    st={'bal':0,'block':0}
    G=solve(P,np.arange(m),t,st).reshape(a,b); N=2**t
    assert G.min()>=1 and G.max()<=N
    e=[(G[1:],G[:-1]),(G[:,1:],G[:,:-1])]
    lip=max(int(np.abs(u-v).max()) for u,v in e); assert lip<=1,lip
    bd=[]
    for i in range(1,N):
        mark=np.zeros((a,b),bool)
        mark[:-1]|=(G[:-1]<=i)&(G[1:]>i); mark[1:]|=(G[1:]<=i)&(G[:-1]>i)
        mark[:,:-1]|=(G[:,:-1]<=i)&(G[:,1:]>i); mark[:,1:]|=(G[:,1:]<=i)&(G[:,:-1]>i)
        assert (G[mark]==i).all(); bd.append(int(mark.sum()))
    sizes=np.bincount(G.ravel(),minlength=N+1)[1:]
    print(f"grid {a}x{b} t={t}: max change {lip}, balance {st['bal']:.3f}, slabs {sizes.min()}..{sizes.max()} of {m}, "
          f"max boundary/sqrt(m) {max(bd)/math.sqrt(m):.2f}",flush=True)
run(200,200,1); run(500,300,2); run(700,700,2); run(1200,1200,3)
