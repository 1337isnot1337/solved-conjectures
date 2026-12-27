"""Test every pair of leading exponents against the two quadratic moment identities.

Usage: python3 leading_pairs_check.py 5^2 7^2 17^2 23^2:0/2 23^2:1/2
Without arguments it runs 5^2 7^2 11^2 13^2 5^3. Needs numpy. The suffix :i/n selects one of n independent parts of the point exponents.

N runs over all exponents with top digit above d=(p-1)/2, D over L < D < q-1 with
L=(q-1)/2. No digit theorem is used. The first filter is the second path family at
equal totals. Survivors are tested with the first family at every admissible pair of
totals. The closed form for the field sums is compared with direct sums on samples.
"""
import itertools, sys, time
import numpy as np
def field(p,m):
    """Powers of a generator as coefficient vectors, their codes and logarithms."""
    q=p**m
    def mulx(v,mod): # v list low first
        c=v[-1]; w=[0]+v[:-1]
        return [(a-c*b)%p for a,b in zip(w,mod)]
    for mod in itertools.product(range(p),repeat=m):
        if mod[0]==0: continue
        v=[1]+[0]*(m-1); seq=[]
        for k in range(q-1):
            seq.append(tuple(v)); v=mulx(v,list(mod))
            if v==[1]+[0]*(m-1): break
        if len(seq)==q-1: break
    else: raise SystemExit('no primitive poly')
    vec=np.array(seq,dtype=np.int64)          # exp table as vectors
    code=(vec*np.array([p**i for i in range(m)])).sum(1)
    log=np.full(q,-1); log[code]=np.arange(q-1)
    return q,vec,code,log
def binom_table(p,q):
    B=np.zeros((q,q),dtype=np.int64); B[0,0]=1
    for n in range(1,q):
        B[n,0]=1; B[n,1:]=(B[n-1,1:]+B[n-1,:-1])%p
    return B
def I_closed(p,m,B,samples=6):
    """Closed form, with a random sample of rows compared with direct field sums."""
    q=p**m; L=(q-1)//2; I=np.zeros((q,2*L+1),dtype=np.int64); sg=1-2*(np.arange(q)%2)
    for e in range(-L,L+1):
        b,c=divmod(e,L); s=1-2*(b%2)
        I[:,e+L]=(s*sg*(B[c+L]-B[c])-s*(c==0))%p
    q,vec,code,log=field(p,m); pw=np.array([p**i for i in range(m)])
    us=np.array([(2*k-1)%(q-1) for k in range(q-1)]); v=(-vec[us])%p; v[:,0]=(v[:,0]+1)%p
    tl=(-log[(v*pw).sum(1)])%(q-1)
    rng=np.random.default_rng(q)
    for e in [0,L,-L]+[int(x) for x in rng.integers(-L,L+1,samples)]:
        x=vec[(np.outer(np.arange(q),tl)+e*us)%(q-1)].sum(1)%p
        assert not x[:,1:].any() and (x[:,0]==I[:,e+L]).all()
    return I
def dead_first(N,D,p,q,L,B,I):
    for H in sorted(range(max(2,2*D-(q-1)),min(q-1,2*D)+1,2),key=lambda H:np.count_nonzero(B[D,1:H]*B[D,H-1:0:-1]%p) or q):
        h=H//2; r=np.arange(1,H); g=B[D,r]*B[D,H-r]%p; r=r[g!=0]; g=g[g!=0]
        if not len(g): continue
        G=int(g.sum()); ev=r%2==0; re=r[ev]; ge=g[ev]
        A=I[:,L+r-h]@g%p                                  # sum_r g_r I(j,r-h), every j
        Zm=(I[0,L-re//2]+I[:,L+re//2]-I[:,L-re//2])%p; le=H-re
        Zl=(I[0,L-le//2]+I[:,L+le//2]-I[:,L-le//2])%p
        for K in range(max(2,2*N-(q-1)),min(q-1,2*N)+1):
            j=np.arange(1,K); w=B[N,j]*B[N,K-j]%p; j=j[w!=0]; w=w[w!=0]
            if not len(w): continue
            W=int(w.sum()); k=K-j
            t=int(I[0,L-h]+I[K,L+h]+I[K,L-h])*W*G+2*int(w@A[j].astype(np.int64))
            t-=2*G*int(w@I[j,L-h])+2*W*int(A[K])
            t+=int(((Zm[j]*Zl[k]%p)@ge%p)@w)
            if t%p: return True
    return False
def run(p,m,part=0,parts=1):
    t=time.time(); q=p**m; d=(p-1)//2; L=(q-1)//2
    assert p > 3 and q*p*p < 2**24    # single precision products stay exact
    B=binom_table(p,q)
    Ns=np.array([N for N in range(q) if N//(q//p)>d][part::parts]); Ds=np.arange(L+1,q-1)
    BN=B[Ns]; BD=B[Ds]; alive=np.ones((len(Ns),len(Ds)),dtype=bool)
    for K in range(2,q,2):
        n=np.nonzero((2*Ns-K<=q-1)&(2*Ns>=K)&alive.any(1))[0]; e=np.nonzero((2*Ds-K<=q-1)&(2*Ds>=K)&alive.any(0))[0]
        if not len(n) or not len(e): continue
        W=(BN[n,1:K]*BN[n,K-1:0:-1]%p).astype(np.float32); G=(BD[e,1:K:2]*BD[e,K-1:0:-2]%p).astype(np.float32)
        lhs=np.rint(W[:,::2]@G.T).astype(np.int64)%p
        rhs=np.outer(np.rint(W.sum(1)).astype(np.int64)%p,np.rint(G.sum(1)).astype(np.int64)%p)%p
        alive[np.ix_(n,e)]&=lhs==rhs
    surv=np.argwhere(alive)
    I=I_closed(p,m,B)
    left=[(int(Ns[a]),int(Ds[b])) for a,b in surv if not dead_first(int(Ns[a]),int(Ds[b]),p,q,L,B,I)]
    assert not left, left
    print(f'q={p}^{m} part {part}/{parts} pairs {alive.size} survive second family {len(surv)} left {len(left)} {left[:8]} t={time.time()-t:.1f}',flush=True)

if __name__ == "__main__":
    for a in sys.argv[1:] or ("5^2", "7^2", "11^2", "13^2", "5^3"):
        a,_,b=a.partition(':'); p,m=map(int,a.split('^')); run(p,m,*(map(int,b.split('/')) if b else ()))
