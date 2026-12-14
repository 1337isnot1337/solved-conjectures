"""Small cross-checks of the arithmetic and graph methods, standard Python."""
from itertools import combinations, permutations, product
from math import gcd

from cover import bits, closure, cost, cycles, returns


def arithmetic():
    for K in range(1, 101):
        M = 2*K+2
        s = K//2
        assert s*M+(s-1)*(M-1) <= 2*K*K+2*K
        for q in range(2, K+2):
            d = M//q
            assert d >= 2
            assert (q-1)*M+q*(d-2)*(d-1) <= 2*K*K+2*K
        for N in range(4*K*K+10*K+8, 4*K*K+10*K+8+4*(K+1)):
            m = 2*N-K-1
            t0 = (N+N//(K+1)+K+1)//2
            t1 = (3*N//2+K+1)//2
            assert t0 <= t1
            assert (2*t0+1-K)*(K+1) > N*(K+2)
            assert 2*(2*t1+1-K) > 3*N
            assert 2*t0+K+4*K*K+2*K <= m
            assert 2*t1+K+2*K*K+2*K <= m
    print("Radius and padding estimates checked for K from 1 to 100.")


def graph_tests():
    I = range(3)
    for mask in range(1 << 9):
        rows = [(mask >> (3*i)) & 7 for i in I]
        arcs = {(i, j) for i, j in product(I, I) if mask >> (3*i+j) & 1}
        through = cycles(rows)
        direct = [set() for i in I]
        for k in range(1, 4):
            for p in permutations(I, k):
                if all(edge in arcs for edge in zip(p, p[1:]+p[:1])):
                    for i in p:
                        direct[i].add(sum(1 << j for j in p))
        assert through == direct
        paths = {(i, i) for i in I}
        hits = returns(rows)
        for k in range(1, 7):
            paths = {(i, j) for i, h in paths for v, j in arcs if v == h}
            assert all(bool(hits[i] >> k & 1) == ((i, i) in paths) for i in I)
    print("Cycles and returns checked on all 512 directed graphs of order three.")


def monoids():
    stop = 16
    for size in range(1, 11):
        for generators in combinations(range(1, 11), size):
            present = {0}
            for k in range(1, stop+1):
                if any(k-g in present for g in generators):
                    present.add(k)
            mask = closure(sum(1 << g for g in generators), stop)
            assert set(bits(mask)) == present
            missing = set(range(stop+1))-present
            expected = 0
            while missing:
                k = min(missing)
                j = k
                while j in missing:
                    missing.remove(j)
                    j += 1
                expected += j-k+((j-k) % 2)
            assert expected == cost(mask, stop)
            if gcd(*generators) == 1:
                lower = (min(generators)-1)*(max(generators)-1)
                assert all(k in present for k in range(lower, stop+1))
    print("Closure and charges checked on 1023 generator sets through length 16.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    arithmetic()
    graph_tests()
    monoids()
