from check_thirty_three import *
def glued(A,B):
    for x,dx in degree(A).items():
        if dx!=1:continue
        n=max(degree(A)).bit_length()
        a=reduce(or_,(c for c in covers(A)[1] if c&x))
        for y in boundary(B):
            if not any(incompatible(B,y,r)for r in boundary(B)):continue
            def attach(e):
                return ((e&~y)<<n)|(x if e&y else 0)
            L=A+tuple(attach(e)for e in B)
            b=attach(reduce(or_,(c for c in covers(B)[1]if c&y)))
            W=[v for v in boundary(L)if not v&(a|b)]
            z=max(degree(L))<<1
            for P,Q in combinations(pairs(L,W),2):
                J=L+(7*z,2*z|P,4*z|Q)
                if allowed(J):yield normalize(J)

def join(A,B,split=False):
    for G,H in ((A,B),(B,A)):
        yield from first(G,H)
        yield from glued(G,H)
        if split:yield from first(G,H,True)

def trees():
    for T in TENS:
        for U in TENS:
            for A in join(T,U,True):
                yield from join(A,SINGLE)
        for A in join(T,SINGLE,True):
            for U in TENS:
                yield from join(A,U)
                covers.cache_clear()

def last(H):
    d=degree(H)
    W=boundary(H)
    leaves=[x for x in W if d[x]==1]
    if not leaves or len(leaves)>2:return None
    t,C=covers(H)
    if t!=11:return None
    C=sorted(C)
    nz={x:int(''.join('1' if c&x else '0' for c in C),2)for x in W}
    P={p:nz[x]|nz[y]for p in pairs(H,W)for x,y in [tuple(bits(p))]}
    # A failed third pair would require two additional positions that
    # were both impossible after hitting the first two pairs.
    broken=0
    x=leaves[0];L=sum(leaves);B=max(d)*2
    for p in P:
        if not p&x:continue
        for q in P:
            if p&q:continue
            Z=P[p]&P[q]
            u=[v for v in W if not v&(p|q) and not Z&nz[v]]
            for i,j in combinations(u,2):
                if i|j not in P or L&~(p|q|i|j):continue
                broken+=1
                assert not allowed(H+(B|p,B|q,B|i|j)),(H,p,q,i|j)
    return len(leaves),broken

if __name__=='__main__':
 seen=set();cnt=Counter()
 for H in trees():
    if H in seen:continue
    seen.add(H)
    if len(seen)<4:print(len(degree(H)),len(H),len(covers(H)[1]),flush=True)
    cnt[last(H)]+=1
    if len(seen)%100==0:print(len(seen),cnt,flush=True)
    covers.cache_clear()
 print('all',len(seen),cnt)

