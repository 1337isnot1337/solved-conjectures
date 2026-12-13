"""Integer checks of the finite steps of power.md. No external packages."""

from collections import Counter, defaultdict
from itertools import combinations_with_replacement, product
from math import isqrt, prod


def guards():
    checks = 0
    for q in (3, 5, 7, 11, 19):
        m = 4*q
        # For a fixed sum of the two real inputs, the two floors sum
        # to that sum rounded down, minus a bit. Cancel the common term.
        possible = {}
        for b, c, carry in product(range(q-1), range(q-1), range(2)):
            residue = (2*(b+c) - carry) % m
            assert possible.setdefault(residue, b+c) == b+c
            checks += 1
        active = range(m, 2*m)
        assert max(active)*2 < 4*m
        assert min(active)*2 > max(active) > 0
    print("low digit and carry choices", checks)


def digit(b, row, den, q):
    """Each row represents integer numerators of coefficients over den."""
    m = 4*q
    assert len(row) == len(b)-1
    return (2*b[-1] + (m*sum(a*x for a, x in zip(row, b)))//den) % m


def torus():
    # A finite grid model. The integer determinant is nonzero mod den.
    prefix = ((0, 5), (3, 4), (4, 3))
    assert {x*x+y*y for x, y in prefix} == {25}
    q, den = 11, 179
    m = 4*q
    differences = [(x-prefix[0][0], y-prefix[0][1]) for x, y in prefix[1:]]
    (a, b), (c, d) = differences
    assert (a*d-b*c) % den
    rows = list(product(range(den), repeat=2))
    assert len({((a*x+b*y) % den, (c*x+d*y) % den)
                for x, y in rows}) == den**2
    for raw in ((0, 0, 0), (1, 2, 3), (9, 0, 6)):
        collisions = 0
        for row in rows:
            vals = [digit(v+(z,), row, den, q) for v, z in zip(prefix, raw)]
            if len(set(vals)) != 1:
                continue
            collisions += 1
            for (u, v), z in zip(differences, raw[1:]):
                err = (m*(u*row[0]+v*row[1])+2*den*(z-raw[0])) % (m*den)
                assert min(err, m*den-err) < den
        assert 0 < collisions <= (2*den//m+1)**2
        print("torus grid", raw, collisions, "of", den**2)


def encode(raw, qs, rows, den):
    n, w = 0, 1
    for i, q in enumerate(qs[:len(raw)]):
        d = digit(raw[:i+1], rows[i], den, q)
        n += (4*q + d)*w
        w *= 16*q
    assert w//4 <= n < w
    return n


def prune(values):
    groups = defaultdict(list)
    for a, b in combinations_with_replacement(sorted(values), 2):
        groups[a+b].append((a, b))
    dropped = set()
    for pairs in groups.values():
        if len(pairs) >= 3:
            dropped.update(b for _, b in pairs)
    assert max(Counter(a+b for a, b in combinations_with_replacement(
        set(values)-dropped, 2)).values(), default=0) <= 2
    return dropped


def forced_triple():
    # Synthetic digits exercise deletion even if random samples have no triples.
    qs = (7, 11, 13)
    rows = ((), (0,), (0, 0))
    large = [(0, 5, 0), (3, 4, 0), (4, 3, 0)]
    small = [(4-x, 5-y) for x, y, _ in large]
    xs = [encode(r, qs, rows, 1) for r in large]
    ys = [encode(r, qs, rows, 1) for r in small]
    assert len(set(xs+ys)) == 6
    assert len({x+y for x, y in zip(xs, ys)}) == 1
    assert prune(xs+ys) == set(xs)
    print("synthetic three-representation sum", xs[0]+ys[0])


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def logs(q):
    assert prime(q)
    for g in range(2, q):
        log = {pow(g, b, q): b for b in range(q-1)}
        if len(log) == q-1:
            return log
    raise AssertionError("primitive root not found")


def prime_blocks():
    qs = (3, 5, 11, 17, 37, 67, 131, 257)
    tables = [logs(q) for q in qs]
    products = [prod(qs[:i]) for i in range(len(qs)+1)]
    den = 179
    rows = [tuple((37*i+31*h+19*i*h) % den for h in range(i))
            for i in range(len(qs))]
    points = {}
    last = 0
    for k in range(5, 9):
        assert 2**k < qs[k-1] < 2**(k+1)
        t = next(i for i in range(k+1) if products[i]**2 >= products[k])
        prefixes = set()
        block = [p for p in range(max(last, qs[k-1])+1,
                                  min(5000, isqrt(products[k])+1)) if prime(p)][:55]
        assert block
        last = max(block)
        for p in block:
            raw = tuple(tab[p % q] for tab, q in zip(tables, qs[:k]))
            assert raw[:t] not in prefixes
            prefixes.add(raw[:t])
            n = encode(raw, qs, rows, den)
            assert n not in points
            points[n] = (p, raw)
    tests = 0
    by_sum = {}
    for x, y in combinations_with_replacement(sorted(points), 2):
        p, b = points[x]
        r, c = points[y]
        l, k = len(b), len(c)
        data = (l, k, tuple(u+v for u, v in zip(b, c)), (p*r) % products[l])
        assert by_sum.setdefault(x+y, data) == data
        if k == l:
            assert p*r == data[-1]
        tests += 1
    print("prime inputs", len(points), "sum pairs", tests,
          "removed", len(prune(points)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    guards()
    torus()
    forced_triple()
    prime_blocks()
