"""Test the all-pair role rank formula against direct triple equations."""
from itertools import combinations
from random import Random
from check_two_node_iid import lca
from check_depth_affine_singleton import rank
from check_joint_close_pair import trie


def verify(S,m):
    depths,levels = trie(S,m)
    by_leaf = dict(zip(S,depths))
    n = len(S)
    P = sum(depths)
    W = sum(levels[lca(x,y,m)] for x,y in combinations(S,2))
    A = P-2*(n-1)
    ids,equations = {},[]
    for x,y,z in combinations(S,3):
        u = lca(x,z,m)
        a,b = lca(x,y,m),lca(y,z,m)
        v,roles = (a,(z,x,y)) if a[0]>b[0] else (b,(x,y,z))
        row = 0
        for i,j in ((0,1),(0,2),(1,2)):
            key = u,v,i,j,tuple(sorted((roles[i],roles[j])))
            k = ids.setdefault(key,len(ids))
            row ^= 1 << k
        equations.append(row)
    counts = {}
    for _,_,_,_,pair in ids:
        counts[pair] = counts.get(pair,0)+1
    for x,y in combinations(S,2):
        assert counts.get((x,y),0)==by_leaf[x]+by_leaf[y]-levels[lca(x,y,m)]-2
    assert len(ids)==(n-1)*P-W-n*(n-1)
    assert rank(equations)==n*P-W-sum(d*(d-1)//2 for d in depths)+A-2*n*(n-1)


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
    print("checked leaf sets:",count)
