"""Exact local dense receiver replay (not used by the written proof)."""
from functools import lru_cache
from random import Random

def hamilton_path(A, W, a, b):
    ix={v:j for j,v in enumerate(sorted(W))}
    nb={v:tuple(A[v]&W) for v in W}
    full=(1<<len(W))-1
    @lru_cache(None)
    def rec(v, used):
        if v==b:
            return (b,) if used==full else None
        for w in nb[v]:
            bit=1<<ix[w]
            if used&bit: continue
            tail=rec(w,used|bit)
            if tail is not None: return (v,)+tail
        return None
    return rec(a,1<<ix[a])

def main():
    r=Random(913037)
    checked=noncomplete=0
    for _ in range(900):
        m=r.randint(3,15)
        b=r.randint(1,m//3)
        A=[set(range(m))-{i} for i in range(m)]
        ds=(m+3*b-1)//2
        es=[(u,v) for u in range(m) for v in range(u)]
        r.shuffle(es)
        for u,v in es:
            if len(A[u])>ds and len(A[v])>ds and r.random()<0.8:
                A[u].remove(v)
                A[v].remove(u)
        if 2*min(map(len,A))-m<3*b-2: continue
        xs=r.sample(range(m),2*b)
        pairs=list(zip(xs[::2],xs[1::2]))
        blocked=set(xs)
        paths=[]
        for u,v in pairs[:-1]:
            opts=A[u]&A[v]-blocked
            assert opts
            w=r.choice(sorted(opts))
            blocked.add(w)
            paths.append((u,w,v))
        u,v=pairs[-1]
        remain=set(range(m))-set(w for path in paths for w in path)
        trail=hamilton_path(A,remain,u,v)
        assert trail is not None
        paths.append(trail)
        assert [(p[0],p[-1]) for p in paths]==pairs
        used=[w for p in paths for w in p]
        assert sorted(used)==list(range(m))
        assert all(v in A[u] for p in paths for u,v in zip(p,p[1:]))
        checked+=1
        noncomplete+=any(len(N)<m-1 for N in A)
    print(f"Checked {checked} dense prescribed pair covers ({noncomplete} noncomplete receivers).")

if __name__=="__main__":
    main()
