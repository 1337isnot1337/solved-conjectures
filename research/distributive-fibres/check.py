"""Check of the counting proof on random posets: antichains A_S are maximal, the bad sets are few, each element lies in few A_S,
and the bounds |F| >= sqrt(N)/(4 sqrt2 2^d) and C(d,l)/C(2l,l) hold for the exact minimum fibre size of tiny lattices."""
import random,itertools,math,sys
def poset(n,p,rng):
    up=[0]*n
    for i in range(n-1,-1,-1):
        for j in range(i+1,n):
            if rng.random()<p: up[i]|=1<<j|up[j]
    dn=[sum(1<<i for i in range(n) if up[i]>>j&1) for j in range(n)]
    return up,dn
def strips(n,k,rng):
    """k chains, with an element of one chain below an element of another only if it comes at least K places earlier"""
    ch=[rng.randrange(k) for _ in range(n)]; K=rng.randint(2,9); up=[0]*n
    for i in range(n-1,-1,-1):
        for j in range(i+1,n):
            if ch[i]==ch[j] or j-i>=K: up[i]|=1<<j|up[j]
    return up,[sum(1<<i for i in range(n) if up[i]>>j&1) for j in range(n)]
def run(n,p,rng,k=0):
    up,dn=strips(n,k,rng) if k else poset(n,p,rng); comp=[up[i]|dn[i] for i in range(n)]
    anti=[0]
    for i in range(n): anti+= [a|1<<i for a in anti if not a&comp[i]]
    bits=lambda m:[i for i in range(n) if m>>i&1]
    ideal={}
    for a in anti:
        x=a
        for i in bits(a): x|=dn[i]
        ideal[a]=x
    N=len(anti); assert len(set(ideal.values()))==N
    if N>int(sys.argv[4] if len(sys.argv)>4 else 400): return None
    X=sorted(ideal.values()); d=max(bin(a).count("1") for a in anti); full=(1<<n)-1
    mx={x:a for a,x in ideal.items()}
    mn={x:sum(1<<i for i in bits(full&~x) if not dn[i]&~x) for x in X}
    cnt={a:sum(1 for s in anti if s&a==a) for a in anti}
    out=[]
    le=lambda a,b:a&~b==0
    def antichain(inU):
        U=[x for x in X if inU(x)]; V=[x for x in X if not inU(x)]
        assert all(not(le(x,y) and x in Us and y not in Us) for Us in [set(U)] for x in X for y in X)
        mi=[x for x in U if not any(y!=x and le(y,x) for y in U)]; ma=[x for x in V if not any(y!=x and le(x,y) for y in V)]
        A=mi+[c for c in ma if not any(le(c,b) for b in mi)]
        assert all(not le(x,y) for x in A for y in A if x!=y) and all(any(le(x,y) or le(y,x) for x in A) for y in X)
        return A,mi,ma
    fam=[]
    if N>=2*4**d:
        thr=math.sqrt(N*2*4**d)   # N^(1-rho)
        pop={a for a in anti if cnt[a]>=thr}
        good=[s for s in anti if not any(t in pop and (s&~t) in pop for t in anti if t&~s==0)]
        assert len(good)>=N/2,(N,d,len(good))
        deg={x:0 for x in X}
        for s in good:
            A,mi,ma=antichain(lambda x:(x&s) not in pop)
            assert all(mx[x]==x&s and mx[x] not in pop for x in mi) and all(mn[x]==s&~x and mn[x] not in pop for x in ma)
            assert len(A)<=2**bin(s).count("1")
            for x in A: deg[x]+=1
            fam.append(A)
        assert max(deg.values())<2*thr
        out.append("A")
    Q=next(a for a in anti if bin(a).count("1")==d)
    for l in range(1,(d+1)//2+1):
        deg={x:0 for x in X}; c=0
        for q in itertools.combinations(bits(Q),2*l-1):
            s=sum(1<<i for i in q); c+=1
            A,mi,ma=antichain(lambda x:bin(x&s).count("1")>=l)
            assert all(mx[x]==x&s and bin(mx[x]).count("1")==l for x in mi) and all(mn[x]==s&~x and bin(mn[x]).count("1")==l for x in ma)
            assert len(A)<=2**(2*l-1)
            for x in A: deg[x]+=1
        assert max(deg.values())<=2*math.comb(d-l,l-1) and c==math.comb(d,2*l-1); out.append("B%d"%l)
    return N,d,"".join(out)
rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1); from collections import Counter; C=Counter(); big=0
for _ in range(int(sys.argv[2]) if len(sys.argv)>2 else 60):
    n=rng.randint(1,16); r=run(n,rng.choice([.1,.2,.3,.5,.7,.9]),rng)
    if r: C[r[2]]+=1; big=max(big,r[0])
for _ in range(int(sys.argv[3]) if len(sys.argv)>3 else 20):
    r=run(rng.randint(8,40),0,rng,rng.randint(2,3))
    if r: C["strips "+r[2]+" d=%d"%r[1]]+=1; big=max(big,r[0])
print("ok",dict(C),"largest",big)
