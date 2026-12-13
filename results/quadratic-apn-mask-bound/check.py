"""Finite cross-checks for the non-bent component proof. Python 3.10+."""

from itertools import combinations, product


def rank(rows):
    basis = {}
    for row in rows:
        while row:
            i = row.bit_length() - 1
            if i not in basis:
                basis[i] = row
                break
            row ^= basis[i]
    return len(basis)


def action(rows, x):
    return sum(((r & x).bit_count() % 2) << i for i, r in enumerate(rows))


def add(a, b):
    return tuple(i ^ j for i, j in zip(a, b))


def compose(a, b):
    cols = [action(a, action(b, 1 << i)) for i in range(len(a))]
    return tuple(action(cols, 1 << i) for i in range(len(a)))


def compression():
    # In bases adapted to a maximum-rank form L, both N and L+N have
    # rank at most rank(L). Test every possible second matrix N.
    n = 4
    counts = []
    for s in range(n + 1):
        pivot = tuple(1 << i if i < s else 0 for i in range(n))
        count = 0
        for a in product(range(1 << n), repeat=n):
            if rank(a) <= s and rank(add(a, pivot)) <= s:
                assert 2 * rank(row >> s for row in a[s:]) <= s
                count += 1
        counts.append(count)
    print("Compression cases by maximum rank 0 through 4:", *counts)


def projections():
    # All ordered pairs of alternating forms of rank 2 with fixed sum J.
    # Here J is its own inverse, so normalization uses multiplication by J.
    j = (2, 1, 8, 4)
    projections = []
    for coeffs in product(range(2), repeat=6):
        a = [0] * 4
        for bit, (u, v) in zip(coeffs, combinations(range(4), 2)):
            a[u] ^= bit << v
            a[v] ^= bit << u
        if rank(a) == rank(add(a, j)) == 2:
            p = compose(j, a)
            assert compose(p, p) == p
            projections.append(p)
    assert len(projections) == 20
    checks = closed = edges = 0
    for p in projections:
        shifts = {add(p, q) for q in projections}
        for u in shifts:
            diag = add(u, add(compose(p, u), compose(u, p)))
            assert diag == compose(u, u)
            for w in shifts:
                commute = compose(u, w) == compose(w, u)
                checks += 1
                if add(u, w) in shifts:
                    assert commute
                    closed += 1
                if commute and rank(add(u, w)) == 4:
                    # An edge with invertible difference separates every
                    # nonzero vector in the first block, as in (5).
                    edges += 1
                    other = compose(w, w)
                    for x in range(1, 16):
                        if not action(p, x):
                            assert action(diag, x) != action(other, x)
                if commute:
                    for x in range(16):
                        if not action(p, x):
                            y = action(j, action(diag, x))
                            assert (y & action(w, x)).bit_count() % 2 == 0
    assert 0 < closed < checks and edges > 0
    print("Normalized projection triples, closed shifts, ordered edges:",
          checks, closed, edges)


def gold(n, modulus):
    def multiply(a, b):
        value = 0
        while b:
            if b & 1:
                value ^= a
            a <<= 1
            if a >> n:
                a ^= modulus
            b >>= 1
        return value

    q = 1 << n
    f = [multiply(x, multiply(x, x)) for x in range(q)]
    for x in range(1, q):
        assert len({f[z] ^ f[z ^ x] for z in range(q)}) == q // 2
    support = []
    covered = set()
    for b in range(q):
        rows = []
        for i in range(n):
            x = 1 << i
            rows.append(sum((((f[x ^ (1 << j)] ^ f[x] ^ f[1 << j]) & b)
                             .bit_count() % 2) << j for j in range(n)))
        kernel = {x for x in range(1, q) if action(rows, x) == 0}
        if b:
            assert kernel.isdisjoint(covered)
            covered.update(kernel)
        support.append(int(bool(kernel)))
    assert covered == set(range(1, q))
    assert sum(support) - 1 == (q - 1) // 3
    anf = support.copy()
    for i in range(n):
        for b in range(q):
            if b & (1 << i):
                anf[b] ^= anf[b ^ (1 << i)]
    degree = max(b.bit_count() for b in range(q) if anf[b])
    assert degree <= n // 2
    # Parity of the support cut by all monomials of degree below n/2.
    for mask in range(q):
        if mask.bit_count() < n // 2:
            assert sum(t for b, t in enumerate(support) if b & mask == mask) % 2 == 0
    print("Gold dimension, nonzero non-bent masks, indicator degree:",
          n, sum(support) - 1, degree)


if __name__ == "__main__":
    compression()
    projections()
    for pair in ((4, 0x13), (6, 0x43), (8, 0x11B)):
        gold(*pair)
