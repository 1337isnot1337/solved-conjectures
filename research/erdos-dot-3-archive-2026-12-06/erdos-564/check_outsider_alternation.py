"""Check bilateral outsider trimming using random single thresholds."""
from random import Random
from itertools import product
from check_two_node_iid import lca


def light_split(S,m):
    best = None
    while len(S)>1:
        d,p = lca(S[0],S[-1],m)
        edge = (2*p+1) << (m-d-1)
        L,R = [x for x in S if x<edge],[x for x in S if x>=edge]
        weight = min(len(L),len(R))
        if best is None or weight>best[0]:
            best = weight,(d,p),L,R
        S = L if len(L)>=len(R) else R
    return best


def trim(S,m,Q,threshold):
    weight,u,L,R = light_split(S,m)
    assert weight*m >= len(S)-1
    def blocks(T):
        z = len(T)//Q
        assert z>=1
        return [T[i*z:(i+1)*z] for i in range(Q)]
    LB,RB = blocks(L),blocks(R)
    def good(T,O):
        lo,hi = O[0],O[-1]
        return [x for x in T if all(not(lo < threshold(u,(a,x>>(m-a))) <= hi)
                                    for a in range(u[0]+1,m))]
    for A,B in product(LB,RB):
        X,Y = good(A,B),good(B,A)
        if 2*((len(A)-len(X))*len(B)+(len(B)-len(Y))*len(A)) <= len(A)*len(B):
            assert min(len(X),len(Y))*8*m*Q >= len(S)
            for T,O in [(X,B),(Y,A)]:
                splits = {lca(T[i],T[i+1],m) for i in range(len(T)-1)}
                for v in splits:
                    assert not(O[0] < threshold(u,v) <= O[-1])
            return X,Y
    raise AssertionError("no simultaneous trimming")


def check(m,k,seed):
    rng = Random(seed)
    Q = max(1,4*m*k)
    D = 8*m*Q
    h = 0
    while D**(h+1) <= 1 << m:
        h += 1
    options = {}
    def threshold(u,v):
        if k==0:
            return 1 << m
        key = u,v
        if key not in options:
            d,p = u
            inner_side = v[1] >> (v[0]-d-1) & 1
            prefix = 2*p+1-inner_side
            width = 1 << (m-d-1)
            options[key] = prefix*width + rng.randrange(width+1)
        return options[key]
    C = [list(range(1<<m))]
    for _ in range(h):
        C = [x for S in C for x in trim(S,m,Q,threshold)]
    assert len(C)==1<<h
    return len(C)


if __name__ == "__main__":
    print([check(m,k,i) for m,k in [(8,0),(14,0),(14,1),(16,1)] for i in range(4)])
