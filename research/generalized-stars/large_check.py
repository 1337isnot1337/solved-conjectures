"""Small exact tests for the large-product theorem. See large.md."""

from itertools import combinations, product
from math import prod

from examples import bound


def selection(N):
    # All union-closed families on N points that contain the empty set.
    sets = range(1 << N)
    count = 0
    for code in range(1, 1 << (1 << N), 2):
        family = {x for x in sets if code >> x & 1}
        if any(x | y not in family for x, y in combinations(family, 2)):
            continue
        missing = max(x.bit_count() for x in sets
                      if not any(y and y & x == y for y in family))
        for u in range(1, N+1):
            for v in range(u, N+1):
                if missing < min(N-u+1, v):
                    assert any(u <= y.bit_count() <= v for y in family)
                    count += 1
    return count


def estimates(n, d):
    r = len(d)+1
    active = [i for i, x in enumerate(d, 1) if x > 1]
    a, b = active[0], active[-1]
    D = prod(d)
    B = D//min(d[a-1], d[b-1])
    s = min(b+1, r-a)
    terms = [n**(r-s)*D**s, n**b*d[b-1]**(r-b)]
    for p in range(a+1, b+1):
        mu = min(d[p-2:b-1])
        if mu > 1:
            terms.append(n**(r-p)*D**(p-1)*mu)
    G = max(terms)
    return G, max(G, n**(r-2)*B*B)


def extension(r):
    # Check the exponent comparison at every possible extension size.
    count = 0
    for a, b in combinations(range(1, r), 2):
        m, c = r-a, r-b
        s = min(b+1, m)
        for l in range(2, c):
            h = min(r-l-(c-l)+1, m-l) + l-2
            assert 2*h >= s
            count += 1
    return count


if __name__ == "__main__":
    print("Family tests", sum(selection(N) for N in range(1, 5)))
    print("Extension tests", sum(extension(r) for r in range(3, 41)))
    for r in range(3, 8):
        total = sharp = 0
        for d in product((1, 2, 3), repeat=r-1):
            if sum(x > 1 for x in d) < 2:
                continue
            D = prod(d)
            for n in sorted({D+1, D+D//3, D*2, D*5}):
                L, U = estimates(n, d)
                assert L <= bound(r, n, d) <= U
                total += 1
                sharp += L == U
        print("Uniformity, comparisons, sharp", r, total, sharp)
