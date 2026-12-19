"""Exact replay for the difference-to-direction count and dense-span case."""
from itertools import combinations
from math import comb


def space_of(S):
    X={0}
    for a in S:
        if a not in X:
            X|={x^a for x in X}
    return X


def directions(S):
    return {tuple(sorted((x^y,x^z,y^z))) for x,y,z in combinations(S,3)}


def run(m=4):
    checked=0
    low=0
    dense=0
    best={}
    for n in range(3,1<<m | 1):
        for U in combinations(range(1,1<<m),n-1):
            S=(0,)+U
            E={x^y for x,y in combinations(S,2)}
            D=directions(S)
            # Also check the stronger ceiling form of the incidence bound.
            assert 3*len(D) >= len(E)*((n-1)//2)
            W=space_of(S)
            if 2*(len(E)+1)<3*n:
                assert len(W)==len(E)+1
                assert 2*n>len(W)
                low+=1
            if 2*n>len(W):
                assert len(D)==(len(W)-1)*(len(W)-2)//6
                dense+=1
            best[n]=min(best.get(n,len(D)),len(D))
            checked+=1
    assert checked==2**((1<<m)-1)-1-((1<<m)-1)
    for n in [3,4,5]:
        assert len(directions([0]+[1<<i for i in range(n-1)]))==comb(n,3)
    print(f"{checked} origin-normalized sets in F2^{m}; "
          f"{low} small-doubling sets; {dense} dense-span sets")
    print("minimum direction counts by size:",best)


if __name__=='__main__':
    run()
