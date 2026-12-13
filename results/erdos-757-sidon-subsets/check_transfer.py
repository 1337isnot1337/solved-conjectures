"""Finite cases for TRANSFER.md. Python 3.12+ with assertions enabled."""

from functools import cache
from itertools import combinations, permutations

from check_thirty_three import TENS, bits, covers, degree, pairs


# In the dual, each of the 13 lines is an original triple.
# Initially record just the points of degrees three or four incident to each line.
def inc(d):
    n = len(d)
    cand = [sum(c) for k in (2, 3) for c in combinations([1 << i for i in range(n)], k)]

    def go(edges, left, start):
        row = edges + tuple(1 << i for i, x in enumerate(left) for _ in range(x))
        if len(row) <= 13:
            yield tuple(sorted(row + (0,) * (13 - len(row))))
        for j in range(start, len(cand)):
            q = cand[j]
            if any((x & q).bit_count() > 1 for x in edges):
                continue
            r = tuple(x - int(bool(q & 1 << i)) for i, x in enumerate(left))
            if min(r) >= 0:
                yield from go(edges + (q,), r, j + 1)

    used = set()
    maps = [
        {q: sum(1 << p[i] for i in range(n) if q & 1 << i) for q in range(1 << n)}
        for p in permutations(range(n))
        if tuple(d[x] for x in p) == d
    ]
    for row in go((), d, 0):
        if row in used:
            continue
        used.update(tuple(sorted(m[x] for x in row)) for m in maps)
        yield row


@cache
def disjoint(z):
    return int.from_bytes(
        bytes(
            sum(1 << b for b in range(8) if not ((8 * i + b) & z)) for i in range(1024)
        ),
        "little",
    )


def bad(rows):
    # A chosen set of high-degree points and a matching of residual degree-two
    # points can complete to a cover of size six by one point per other edge.
    no = 0
    n = max(rows).bit_length()
    for s in range(1 << n):
        r = sum(1 << i for i, x in enumerate(rows) if not (s & x))
        need = r.bit_count() + s.bit_count() - 6
        if need <= 0:
            return 1
        u = r
        while u:
            if u.bit_count() >= 2 * need:
                no |= 1 << u
            u = (u - 1) & r
    return no


def complete(rows):
    no = bad(rows)
    if no & 1:
        return
    free = [3 - x.bit_count() for x in rows]
    adj = [0] * 13

    def search(match):
        # Process a line all at once. Lines with identical pasts can be
        # permuted, so in each such class use an initial segment.
        k = max(free)
        if not k:
            yield tuple(adj)
            return
        i = free.index(k)
        free[i] = 0
        choices = []
        pred = {}
        last = {}
        for j in range(13):
            if free[j] and not rows[j] & rows[i]:
                w = rows[j], adj[j]
                if w in last:
                    pred[j] = last[w]
                last[w] = j
                choices.append(j)
        for ns in combinations(choices, k):
            if any(j in pred and pred[j] not in ns for j in ns):
                continue
            M = match
            for j in ns:
                z = 1 << i | 1 << j
                M |= (match & disjoint(z)) << z
            if no & M:
                continue
            for j in ns:
                free[j] -= 1
                adj[j] |= 1 << i
                adj[i] |= 1 << j
            yield from search(M)
            for j in ns:
                free[j] += 1
                adj[j] ^= 1 << i
                adj[i] ^= 1 << j
        free[i] = k

    yield from search(1)


def build(A, B):
    rows = list(A)
    for i, m in enumerate(B):
        for j in range(i + 1, 13):
            if m & 1 << j:
                p = 1 << max(rows).bit_length()
                rows[i] |= p
                rows[j] |= p
    return tuple(rows)


def forbidden(H):
    # At a point x, any three incident lines give three disjoint pairs.
    # F occurs if they split into two transversal lines.
    # Q occurs if two centres give the same six-point union.
    seen = {}
    for x, d in degree(H).items():
        if d < 3:
            continue
        for a, b, c in combinations([e ^ x for e in H if e & x], 3):
            v = a | b | c
            if seen.get(v, x) != x:
                return True
            seen[v] = x
            if any(v & e == e and v ^ e in H for e in H):
                return True
    return False


def blocked(H):
    n, C = covers(H)
    assert n == 7
    V = degree(H)
    assert len(V) == 17 and min(V.values()) >= 2
    # One bit for each minimum transversal.
    S = {v: sum(1 << i for i, t in enumerate(C) if t & v) for v in V}
    assert all(S[a] & S[b] for a, b in combinations(V, 2))
    mask = {p: S[a] | S[b] for p in pairs(H, V) for a, b in [tuple(bits(p))]}
    x = max(V) * 2
    missed = 0
    for p, q in combinations(mask, 2):
        if p & q:
            continue
        hit = mask[p] & mask[q]
        assert hit
        absent = [v for v in V if not v & (p | q) and not hit & S[v]]
        if len(absent) >= 2:
            missed += 1
            assert forbidden(H + (x | p, x | q))
    covers.cache_clear()
    return missed


def extension():
    T = TENS[0]
    assert not forbidden(T)
    assert all((a & b).bit_count() <= 1 for a, b in combinations(T, 2))
    assert all(
        len(degree(A)) >= len(A) + 2 for k in range(1, 8) for A in combinations(T, k)
    )
    assert covers(T)[0] == 4
    assert all(covers(T[:i] + T[i + 1 :])[0] == 3 for i in range(len(T)))
    assert all(any(t & p for t in covers(T)[1]) for p in (1, 2))
    assert not any(t & 3 == 3 for t in covers(T)[1])
    # Every nontrivial partition of F or Q shares at least three points.
    F = (7, 25, 97, 42, 84)
    Q = (41, 81, 50, 194, 76, 164)
    for H in (F, Q):
        assert forbidden(H)
        for k in range(1, len(H)):
            for A in combinations(H, k):
                assert len(degree(A).keys() & degree(set(H) - set(A)).keys()) >= 3


if __name__ == "__main__":
    extension()
    for d in [(4, 4, 3), (4, 3, 3, 3), (3, 3, 3, 3, 3)]:
        cases = safe = tests = 0
        for r in inc(d):
            for m in complete(r):
                cases += 1
                H = build(r, m)
                if forbidden(H):
                    continue
                safe += 1
                tests += blocked(H)
        print(
            "Initial degrees, completions, admissible lists, missed choices",
            d,
            cases,
            safe,
            tests,
        )
