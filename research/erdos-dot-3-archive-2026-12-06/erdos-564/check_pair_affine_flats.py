"""Check the prefix-flat local spaces and dual surjectivity criterion."""
from itertools import product
from check_depth_affine_singleton import rank


def addresses(d):
    for i in range(d-1):
        for p in range(1 << i):
            for j in range(i+1,d):
                for v in range(p << (j-i), (p+1) << (j-i)):
                    next_bit = v >> (j-i-1) & 1
                    opposite = 2*p + (1-next_bit)
                    local = [(1 << d) | z for z in range(1 << d)
                             if z >> (d-i-1) == opposite]
                    yield i, p, j, v, local


def check():
    spaces = 0
    for d in range(2,10):
        P = 0
        for i,p,j,v,S in addresses(d):
            assert rank(S) == d-i
            assert rank(S+[1]) == d-i
            P += 1
        assert P == (d-2)*(1 << d)+2
        spaces += P
    count = 0
    for d, q in [(2,1),(2,2),(2,3),(2,4),(3,1),(3,2)]:
        S = [s[-1] for s in addresses(d)]
        target_rank = sum(map(rank,S))
        for C in product(range(1 << q), repeat=len(S)):
            dual = []
            for c,V in zip(C,S):
                for v in V:
                    dual.append(sum(v << (k*(d+1)) for k in range(q) if c >> k & 1))
            assert (rank(dual) == target_rank) == (rank(C) == len(S))
            count += 1
    print("local spaces and suffix matrices checked:",spaces,count)


if __name__ == "__main__":
    check()
