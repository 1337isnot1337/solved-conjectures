"""Verify deterministic outsider-type pruning by direct triple checks."""
from itertools import combinations
from random import Random
from check_two_node_iid import lca


def prune(S, m, height, type_at):
    if height == 0:
        return [S[0]]
    best = None
    T = S
    while len(T) >= 2:
        d, p = lca(T[0], T[-1], m)
        t = (2*p+1) << (m-d-1)
        L = [x for x in T if x < t]
        R = [x for x in T if x >= t]
        k = min(len(L),len(R))
        if best is None or k > best[0]:
            best = (k,(d,p),L,R)
        T = L if len(L) >= len(R) else R
    assert best is not None and best[0]*m >= len(S)-1
    _, u, L, R = best
    out = []
    for side, branch in enumerate((L,R)):
        fibers = {}
        for x in branch:
            fibers.setdefault(type_at(u,side,x),[]).append(x)
        kept = max(fibers.values(),key=len)
        out += prune(kept,m,height-1,type_at)
    return out


def check(m,Q,seed):
    rng = Random(seed)
    values = {}
    def type_at(u,side,x):
        key = u,side,x
        if key not in values:
            values[key] = rng.randrange(Q)
        return values[key]
    h = 1
    while (2*m*Q)**h <= 1 << (m-1):
        h += 1
    S = prune(list(range(1 << m)),m,h,type_at)
    assert len(S) == 1 << h
    witness = {}
    for x,y,z in combinations(S,3):
        a,b = lca(x,y,m),lca(y,z,m)
        u = lca(x,z,m)
        v,s,side = (a,z,1) if a[0] > b[0] else (b,x,0)
        t = type_at(u,side,s)
        assert witness.setdefault((u,v),t) == t
    return h


if __name__ == "__main__":
    cases = [(m,Q,i) for m in range(4,13) for Q in range(2,6) for i in range(5)]
    cases += [(16,2,i) for i in range(4)]
    print(len(cases),max(check(*p) for p in cases))
