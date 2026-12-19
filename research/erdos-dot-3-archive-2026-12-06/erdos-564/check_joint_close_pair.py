"""Check joint close-pair ranks and the balanced weight bound."""
from itertools import combinations
from random import Random
from check_two_node_iid import lca
from check_depth_affine_singleton import rank


def trie(S,m,level=0):
    if len(S)==1:
        return [level],{}
    d,p = lca(S[0],S[-1],m)
    u = (d,p)
    e = (2*p+1) << (m-d-1)
    dl,L = trie([x for x in S if x<e],m,level+1)
    dr,R = trie([x for x in S if x>=e],m,level+1)
    return dl+dr,{u:level,**L,**R}


def verify(S,m):
    D,levels = trie(S,m)
    n = len(S)
    P = sum(D)
    W = sum(levels[lca(x,y,m)] for x,y in combinations(S,2))
    A = P-2*(n-1)
    ids,equations = {},[]
    for x,y,z in combinations(S,3):
        u = lca(x,z,m)
        a,b = lca(x,y,m),lca(y,z,m)
        v,s,t,w = (a,z,x,y) if a[0]>b[0] else (b,x,y,z)
        i = ids.setdefault((u,v,s),len(ids))
        j = ids.setdefault((u,v,t,w),len(ids))
        equations.append((1 << i) ^ (1 << j))
    assert rank(equations)==n*(n-1)-P+W-A


def balanced(n,m,p=0,d=0):
    if n==1:
        return [p << (m-d)]
    return balanced(n//2,m,2*p,d+1)+balanced(n-n//2,m,2*p+1,d+1)


if __name__ == "__main__":
    count = 0
    for m in range(1,4):
        for n in range(1,(1 << m)+1):
            for S in combinations(range(1 << m),n):
                verify(S,m)
                count += 1
    rng = Random(564)
    for _ in range(300):
        verify(sorted(rng.sample(range(16),rng.randrange(1,17))),4)
        count += 1
    for n in range(2,257):
        m = (n-1).bit_length()
        S = balanced(n,m)
        D,levels = trie(S,m)
        for x in S:
            assert sum(levels[lca(x,y,m)] for y in S if y!=x) <= n
    print(count, "rank cases and 255 balanced shapes")
