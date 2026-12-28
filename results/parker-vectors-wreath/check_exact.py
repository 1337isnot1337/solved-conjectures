"""Exact checks for the Parker vector theorem. Standard library only.

For every partial order on two to four labelled points and several choices of factors
the script lists all elements of the generalised wreath product, unless there are too
many, and computes its Parker vector as an exact average. It compares the vector with
the formula in part 1 of the theorem and with the product formula in part 2, which must
hold exactly when incomparable factors have coprime orders. For small groups it also
counts the orbits on cycles directly.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, prod

LIMIT = 100000                            # largest group order for three factors


def need(cond, what):
    if not cond:
        print("FAILED:", what)
        raise SystemExit(1)


def closure(gens, n):
    one = tuple(range(n))
    seen, todo = {one}, [one]
    while todo:
        g = todo.pop()
        for s in gens:
            h = tuple(s[a] for a in g)
            if h not in seen:
                seen.add(h)
                todo.append(h)
    return sorted(seen)


def cycles(g):
    seen, out = set(), []
    for x in range(len(g)):
        if x not in seen:
            c = [x]
            while g[c[-1]] != x:
                c.append(g[c[-1]])
            seen.update(c)
            out.append(tuple(c))
    return out


def parker_average(group):
    count, size = Counter(), 0
    for g in group:
        size += 1
        for c in cycles(g):
            count[len(c)] += len(c)
    vec = {k: Fraction(v, size) for k, v in count.items()}
    need(all(v.denominator == 1 for v in vec.values()), "Parker vector is integral")
    return {k: int(v) for k, v in vec.items()}, size


def parker_orbits(group):
    group = list(group)

    def norm(c):
        i = c.index(min(c))
        return c[i:] + c[:i]
    todo = {norm(c) for g in group for c in cycles(g)}
    out = Counter()
    while todo:
        c = next(iter(todo))
        todo -= {norm(tuple(g[a] for a in c)) for g in group}
        out[len(c)] += 1
    return dict(out)


def valuation(p, k):
    e = 0
    while k % p == 0:
        k, e = k // p, e + 1
    return e


def product_length(ks, r):
    return prod(ks)


def chain_length(ks, r):
    """Product over primes p of p^m, m = largest sum of v_p(k_i) over a chain."""
    n, out = len(ks), 1
    chains = [C for C in product((0, 1), repeat=n)
              if all((i, j) in r or (j, i) in r for i in range(n) for j in range(i) if C[i] and C[j])]
    for p in range(2, max(ks) + 1):
        if all(p % q for q in range(2, p)):
            out *= p ** max(sum(valuation(p, k) for k, c in zip(ks, C) if c) for C in chains)
    return out


def formula(vectors, r, length):
    out = Counter()
    for choice in product(*(v.items() for v in vectors)):
        out[length([k for k, _ in choice], r)] += prod(m for _, m in choice)
    return dict(out)


def posets(n):
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
    for bits in product((0, 1), repeat=len(pairs)):
        r = {p for p, b in zip(pairs, bits) if b}
        if any((j, i) in r for i, j in r):
            continue
        if all((i, l) in r for i, j in r for k, l in r if j == k):
            yield r                       # (i, j) in r means i < j


def wreath(factors, r):
    """All elements of the generalised wreath product as permutations."""
    n = len(factors)
    deg = [len(G[0]) for G in factors]
    X = list(product(*map(range, deg)))
    index = {x: a for a, x in enumerate(X)}
    up = [[j for j in range(n) if (i, j) in r] for i in range(n)]
    dom = [list(product(*(range(deg[j]) for j in up[i]))) for i in range(n)]
    where = [[dom[i].index(tuple(x[j] for j in up[i])) for x in X] for i in range(n)]
    for f in product(*(product(factors[i], repeat=len(dom[i])) for i in range(n))):
        yield tuple(index[tuple(f[i][where[i][a]][x[i]] for i in range(n))] for a, x in enumerate(X))


def order(factors, r):
    n = len(factors)
    return prod(len(factors[i]) ** prod(len(factors[j][0]) for j in range(n) if (i, j) in r) for i in range(n))


C2 = closure([(1, 0)], 2)
C2f = closure([(1, 0, 2)], 3)             # one fixed point
C3 = closure([(1, 2, 0)], 3)
C4 = closure([(1, 2, 3, 0)], 4)
C5 = closure([(1, 2, 3, 4, 0)], 5)
S3 = closure([(1, 0, 2), (1, 2, 0)], 3)
POSETS = {n: list(posets(n)) for n in (2, 3, 4)}
need([len(POSETS[n]) for n in (2, 3, 4)] == [3, 19, 219], "number of partial orders on labelled points")

need(parker_average(wreath([C2, C2], set()))[0] == {1: 1, 2: 3}, "C2 x C2 as on Cameron's page")
need(parker_average(wreath([C2, C2], {(0, 1)}))[0] == {1: 1, 2: 2, 4: 1}, "C2 wr C2 as on Cameron's page")

FAMILIES = {
    "S3,C2": ([S3, C2], LIMIT), "S3,C5": ([S3, C5], LIMIT), "C4,C2": ([C4, C2], LIMIT),
    "C2,C3,C5": ([C2, C3, C5], LIMIT), "C2,C2,C3": ([C2, C2, C3], LIMIT), "C4,C2,C2": ([C4, C2, C2], 5000),
    "C2 with a fixed point,C3,C2": ([C2f, C3, C2], LIMIT), "C2,C2,C2,C2": ([C2, C2, C2, C2], 1100),
    "C2,C3,C2,C2": ([C2, C3, C2, C2], 1300),
}
N = {(0, 2), (1, 2), (1, 3)}              # a < c, b < c, b < d
need(N in POSETS[4], "N is a partial order")
for name, (factors, limit) in FAMILIES.items():
    n = len(factors)
    base = [parker_average(G)[0] for G in factors]
    done = equal = direct = 0
    vectors = set()
    for r in POSETS[n]:
        size = order(factors, r)
        if size > limit:
            need(r != N, "N is small enough to be checked")
            continue
        vec, count = parker_average(wreath(factors, r))
        need(count == size, "order of the group")
        need(vec == formula(base, r, chain_length), f"part 1 for {name} and {sorted(r)}")
        ok = all((i, j) in r or (j, i) in r or gcd(len(factors[i]), len(factors[j])) == 1
                 for i in range(n) for j in range(i))
        need((vec == formula(base, r, product_length)) == ok, f"part 2 for {name} and {sorted(r)}")
        if size <= 200 and n < 4:
            W = list(wreath(factors, r))
            need(len(set(W)) == size, "distinct families give distinct permutations")
            need(parker_orbits(W) == vec, "orbits on cycles")
            direct += 1
        done += 1
        equal += ok
        vectors.add(tuple(sorted(vec.items())))
    need(done > 0, "some poset was checked")
    print(f"{name}: {done} of {len(POSETS[n])} posets checked, {equal} satisfy the condition, "
          f"{len(vectors)} different vectors, orbits counted directly for {direct}", flush=True)
print("all checks passed")
