from gen import *
from random import Random
import time

def final(H, seed=1, n=256):
    d=degree(H)
    W=boundary(H)
    leaves=[x for x in W if d[x]==1]
    L=sum(leaves)
    E=tuple(tuple(bits(e)) for e in H)
    full=(1<<len(H))-1
    by_pt={p: sum(1<<j for j,e in enumerate(H) if e&p) for p in d}
    @lru_cache(None)
    def cost(m):
        if m==0:return 0
        return 1+min(cost(m&~by_pt[x]) for x in E[(m&-m).bit_length()-1])
    k=cost(full)
    s=8*len(d)+7*len(H)+4-33*k
    if s not in (2,3):return (s,)
    rng=Random(seed)
    @lru_cache(None)
    def options(m):
        return [(x,m&~by_pt[x]) for x in E[(m&-m).bit_length()-1] if cost(m&~by_pt[x])+1==cost(m)]
    T=set()
    for _ in range(n):
        m,v=full,0
        while m:
            x,m=rng.choice(options(m))
            v|=x
        T.add(v)
    masks={p:sum(1<<i for i,v in enumerate(T) if p&v) for p in W}
    P={pq:masks[p]|masks[q] for pq in pairs(H,W) for p,q in [tuple(bits(pq))]}
    ok=set()
    t=r=0
    root=max(d)<<1
    @lru_cache(None)
    def feasible(m):
        return cost(full&~sum0(m))==k-m.bit_count()
    def sum0(m):
        val=0
        for p in bits(m):val|=by_pt[p]
        return val
    star=[p for p in P if p&leaves[0]]
    other=[q for q in P if not q&leaves[0]]
    for a in star:
      R=[p for p in other if not p&a]
      for b,c in combinations(R,2):
        if b&c or L&~(a|b|c):continue
        t+=1
        if P[a]&P[b]&P[c]:continue
        r+=1
        if any(feasible(p|q|u) for p in bits(a) for q in bits(b) for u in bits(c)): continue
        K=H+(a|root,b|root,c|root)
        if allowed(K):
           print('fail',H,K,k,len(T),a,b,c)
           raise AssertionError
        ok.add((a,b,c))
    states=cost.cache_info().currsize
    num=feasible.cache_info().currsize
    for fn in [cost,feasible,options]: fn.cache_clear()
    return len(d),k,t,len(T),r,len(ok),states,num

if __name__=='__main__':
   start=time.time()
   C=Counter()
   for i,(key,H) in enumerate(gen()):
       t1=time.time()
       res=final(H)
       C[res[0],res[5]]+=1
       if i%25==0:print(i,key,res,time.time()-t1,time.time()-start)
   print(C)

