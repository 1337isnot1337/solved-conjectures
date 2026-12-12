"""Finite tests for the Fourier denominator theorem. Standard library only."""

from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations, product
from math import gcd

counts = Counter()


def dot(u, x):
    return (u & x).bit_count() & 1


def chi(u, x):
    return 1 - 2*dot(u, x)


def rank(vectors):
    basis = {}
    for x in vectors:
        while x:
            k = x.bit_length()
            if k not in basis:
                basis[k] = x
                break
            x ^= basis[k]
    return len(basis)


def span(vectors):
    out = {0}
    for x in vectors:
        if x not in out:
            out |= {x ^ y for y in out}
    return out


def walsh(values):
    a = list(values)
    d = 1
    while d < len(a):
        for k in range(0, len(a), 2*d):
            for i in range(k, k+d):
                a[i], a[i+d] = a[i] + a[i+d], a[i] - a[i+d]
        d *= 2
    return a


def components(edges):
    reach = {}
    for x in edges:
        reached = set()
        stack = [x]
        while stack:
            y = stack.pop()
            if y not in reached:
                reached.add(y)
                stack.extend(edges[y] - reached)
        reach[x] = reached
    return {frozenset(C) for C in reach.values() if all(reach[y] == C for y in C)}


def signature(x, L):
    return tuple(dot(x, v) for v in sorted(L))


def square(x, n):
    return sum(x << (n*i) for i in range(n) if x & (1 << i))


def terminal(a, Q, U, edges):
    """Independently reconstruct the components and count their active cosets."""
    S = set(U)
    k = rank(S)
    union_T = set()
    local_ranks = price = loss = 0
    active = set()
    sinks = components(edges)
    assert sinks
    counts["terminal examples"] += 1
    counts["multiple sinks"] += (len(sinks) >= 2)
    counts["one way"] += any(x not in edges[y] for x in S for y in edges[x])
    outside = set(S)
    for C in sinks:
        assert all(edges[x] and edges[x] <= C for x in C)
        assert all(x in edges[y] for x in C for y in edges[x])
        L = span(set.union(*(U[x] for x in C)))
        assert C == {x for x in S if any(dot(x, u) for u in L)}
        assert len({abs(a[x]) for x in C}) == 1
        fibres = defaultdict(list)
        for x in C:
            fibres[signature(x, L)].append(x)
        T = {x ^ y for F in fibres.values() for x in F for y in F}
        assert T == span(T)
        for F in fibres.values():
            assert {F[0] ^ t for t in T} == set(F)
            assert all(U[x] == U[F[0]] for x in F)
        assert all(len({a[x ^ t] // a[x] for x in C}) == 1 for t in T)
        outside -= C
        union_T |= T
        n = len(fibres)
        h = rank(C) - rank(T)
        # Compute tensor dimension before taking the quotient too.
        d = rank(C)
        assert rank(square(x, k) for x in C) == d*(d+1)//2
        assert n >= h*(h+1)//2 and n >= 3
        x = min(C)
        B = {v for v in range(len(a)) if all(a[x ^ t] == chi(v, t)*a[x] for t in T)}
        assert len(B)*len(T) == len(a)
        assert not (active & B)
        active |= B
        p = Q // len(T)
        assert p >= 2 and p*len(T) == Q
        # The sum over C is an integral trigonometric polynomial on V.
        # On each coset of L its constant complement is determined by the
        # other terms. Averaging over L removes all terms of C.
        other = [a[y] if y not in C else 0 for y in range(len(a))]
        b = walsh(other)
        c0, = {abs(b[v]) for v in B}
        assert c0*c0 + n*a[x]**2*len(T)**2 == Q*Q
        c = c0 // len(T)
        assert c*len(T) == c0 and h <= 2*p - c - 1
        local_ranks += h
        price += p - 1
        loss += p - c
        counts["nonsingleton fibres"] += (len(T) > 1)
    assert outside <= union_T
    assert k <= rank(union_T) + local_ranks
    assert a[0] <= Q - loss
    assert rank(union_T) + price <= Q - 1


def test_sign(values):
    counts["signs"] += 1
    N = len(values)
    w = walsh(values)
    factor = reduce(gcd, w)
    Q = N // factor
    j = max(range(N), key=lambda i: abs(w[i]))
    a = [w[i ^ j] // factor * (1 if w[j] > 0 else -1) for i in range(N)]
    S = [x for x in range(1, N) if a[x]]
    k = rank(S)
    assert k + a[0] <= 2*Q-1
    counts["equalities"] += (k + a[0] == 2*Q-1)
    if not S or (1 << k) != N:
        return
    # The restrictions are considered in decreasing order of coefficient.
    # Stop as soon as the elementary dimension induction applies.
    U = {}
    for x in sorted(S, key=lambda y: -abs(a[y])):
        eps = -1 if a[x] > 0 else 1
        live = [y for y in S if a[y] != eps*a[x ^ y]]
        period_dim = k - rank(live + [x])
        if period_dim == 0:
            assert k - 1 + a[0] + abs(a[x]) <= 2*Q - 1
            counts["easy restrictions"] += 1
            return
        U[x] = {v for v in range(N) if not dot(x, v) and all(not dot(y, v) for y in live)}
        assert len(U[x]) == 1 << period_dim
        if N <= 16:
            # Compare the period space directly with the truth table.
            H = [v for v in range(N) if chi(x, v) == -eps]
            F = walsh(a)
            assert U[x] == {u for u in range(N) if not dot(x, u)
                            and all(F[v] == F[v ^ u] for v in H)}
    edges = {x: {y for y in S if any(dot(y, u) for u in U[x])} for x in S}
    for x in S:
        for y in edges[x]:
            assert x ^ y in S
            assert {v for v in U[y] if not dot(x, v)} <= U[x]
            assert len(U[y]) <= len(U[x])
            assert (len(U[y]) == len(U[x])) == (x in edges[y])
    terminal(a, Q, U, edges)


def selector(P):
    # Sparse table of coefficients on scale P, using 2P-1 coordinates.
    if P == 1:
        return {1: 1}
    out = {}
    sub = selector(P//2)
    for x, a in sub.items():
        out[x << 1] = out[(x << 1) | 1] = a
        out[x << P] = a
        out[(x << P) | 1] = -a
    return out


def test_selector(P):
    a = selector(P)
    assert len(a) == P*P and set(map(abs, a.values())) == {1}
    assert rank(a) == 2*P-1
    x0 = next(iter(a))
    assert rank(y ^ x0 for y in a) == 2*P-2
    # Verify that the square of the Fourier expansion is identically one.
    b = Counter()
    for x, y in combinations(a, 2):
        b[x ^ y] += a[x]*a[y]
    assert all(v == 0 for v in b.values())


def test_recursive_example():
    # Direct truth tables for the first two signs of Khalyavin et al.
    base = [1 - 2*((dot(3, u) & dot(12, u)) ^ dot(5, u)) for u in range(16)]
    first = []
    for u in range(1024):
        x, y, z = u & 15, (u >> 4) & 15, u >> 8
        f = base[y]*chi(x, 15) if dot(3, z) else base[x]*chi(y, 15)
        first.append(f*chi(z, 1))
    R = {5, 6, 9, 10}
    n = 4
    for j in range(6):
        if j <= 1:
            table = (base, first)[j]
            spec = {(i ^ ((1 << n)-1)): abs(w) for i, w in enumerate(walsh(table)) if w}
            assert set(spec) == R and set(spec.values()) == {1 << (n-j-1)}
        assert len(R) == 4**(j+1)
        assert rank(R) == 2**(j+2)-1
        x = min(R)
        assert rank(x ^ y for y in R) == 2**(j+2)-2
        R = {(x << b) | (z << (2*n)) for x in R for b in (0, n) for z in (1, 2)}
        n = 2*n + 2


def test_active_sets():
    # One two-bit AND for each of k addresses, constant positive elsewhere.
    # These include multiple sinks, fibres of size >1, and one-way edges.
    for r in (1, 2):
        for k in ((1 << r) - 1, 1 << r):
            table = []
            for v in range(1 << (r+2*k)):
                address = v % (1 << r)
                pair = (v >> (r+2*address)) & 3
                table.append(-1 if address < k and pair == 3 else 1)
            test_sign(table)
    assert counts["multiple sinks"] > 0
    assert counts["one way"] > 0
    assert counts["nonsingleton fibres"] > 0


def bent_family(m):
    Q = 1 << m
    points = list(product(range(Q), repeat=2))
    base = [dot(x, y) for x, y in points]
    directions = [[int(y == j) for x, y in points] for j in range(Q)]
    for i in range(m):
        for j in range(1 << i):
            directions.append([int(y % (1 << i) == j and dot(x, 1 << i)) for x, y in points])
    evals = [sum(b << j for j, b in enumerate(row)) for row in zip(*directions)]
    assert len(directions) == rank(evals) == 2*Q-1
    assert rank(x ^ evals[0] for x in evals) == 2*Q-2
    assert len(set(evals)) == Q*Q
    table = []
    for v in range(1 << len(directions)):
        transform = walsh([1-2*(b ^ dot(v, x)) for b, x in zip(base, evals)])
        assert all(abs(w) == Q for w in transform)
        table.append(transform[0] // Q)
    # Invert the evaluation construction and check signs, magnitudes and indices.
    got = {i: w for i, w in enumerate(walsh(table)) if w}
    assert got == {x: (1-2*b)*(len(table)//Q) for b, x in zip(base, evals)}
    return len(table)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for n in range(1, 5):
        for tail in product((-1, 1), repeat=(1 << n)-1):
            test_sign((1,) + tail)
    print(f"{counts['signs']:,} signs up to global negation, {counts['equalities']} equalities.")
    print(f"{counts['easy restrictions']:,} direct restrictions and "
          f"{counts['terminal examples']} terminal-component cases at full rank.")
    test_recursive_example()
    print("Recursive example checked on two truth tables and six supports.")
    test_active_sets()
    print("Four further address examples passed, including multiple sinks and one-way edges.")
    for i in range(6):
        test_selector(1 << i)
    print("Selector rank, sparsity and signed convolution passed at powers of two through 32.")
    print("Sizes of bent families checked in full:", [bent_family(m) for m in (1, 2, 3)])
