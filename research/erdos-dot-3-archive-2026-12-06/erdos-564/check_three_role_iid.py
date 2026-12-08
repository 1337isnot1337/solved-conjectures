"""Check three-role constraint rank by direct triple equations."""
from itertools import combinations
from random import Random
from check_two_node_iid import lca
from check_depth_affine_singleton import rank


def depths(S,m,d=0):
    if len(S)==1:
        return [d]
    a,b = lca(S[0],S[-1],m)
    edge = (2*b+1) << (m-a-1)
    return depths([x for x in S if x<edge],m,d+1)+depths([x for x in S if x>=edge],m,d+1)


def verify(S,m):
    variables = {}
    equations = []
    for x,y,z in combinations(S,3):
        u = lca(x,z,m)
        a,b = lca(x,y,m),lca(y,z,m)
        v,roles = (a,(z,x,y)) if a[0]>b[0] else (b,(x,y,z))
        row = 0
        for i,w in enumerate(roles):
            j = variables.setdefault((u,v,i,w),len(variables))
            row ^= 1 << j
        equations.append(row)
    D = depths(S,m)
    P = sum(D)
    n = len(S)
    A = P-2*(n-1)
    E = n*(n-1)-P+sum(d*(d-1)//2 for d in D)-2*A
    assert rank(equations)==E
    for x,d in zip(S,D):
        assert sum(1 for u,v,i,w in variables if w==x) == n-1-d+d*(d-1)//2


if __name__ == "__main__":
    count = 0
    for m in range(1,4):
        for n in range(1,(1 << m)+1):
            for S in combinations(range(1 << m),n):
                verify(S,m)
                count += 1
    rng = Random(564)
    for _ in range(300):
        S = sorted(rng.sample(range(16),rng.randrange(1,17)))
        verify(S,4)
        count += 1
    print("checked leaf sets:",count)
