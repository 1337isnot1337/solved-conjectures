"""Inductive tests on marked noncubic points. Run with Python 3.12+ and assertions."""

from collections import defaultdict
from functools import cache
from itertools import combinations, permutations, product

from check_thirty_three import TENS, boundary, covers

limit = 6

ROOT = {"P": 3, "R": 2, "Z": 2}


def top(family):
    A = []
    for x in sorted(set(family), key=lambda q: (-q.bit_count(), q)):
        if not any(x & y == x for y in A):
            A.append(x)
    return tuple(A)


def operations():
    # Output type, two input types, links, new ordered root, old points
    # becoming ordinary, and the point identified with 0 (only for Y).
    # Positions 0..2 are in A, 3..5 in B, 6..8 are new.
    for t in "PRZ":
        for i in [4, 5] if t == "P" else [4]:
            for c, d in [(3, i), (i, 3)]:
                extra = tuple(
                    v
                    for v in range(3, 3 + ROOT[t])
                    if v not in (c, d) or (t != "Z" and v == 3)
                )
                yield ("R", "P", t, ((6, 7, 0), (7, 1, c), (7, 2, d)), (6, 0), extra, None)
                yield (
                    "Z",
                    "P",
                    t,
                    ((6, 7, 0), (6, 1, c), (7, 2, d)),
                    (6, 7),
                    (0,) + extra,
                    None,
                )
                # Repeated leaf of the left input in Z.
                for left in "PR":
                    for j in range(1, ROOT[left]):
                        free = tuple(h for h in range(1, ROOT[left]) if h != j)
                        yield (
                            "Z",
                            left,
                            t,
                            ((6, 7, j), (6, 0, c), (7, 0, d)),
                            (6, 7),
                            free + extra,
                            None,
                        )
        # Y identifies two leaves or uses a leaf of B on both links.
        if t == "P":
            for p, q in [(4, 5), (5, 4)]:
                yield ("P", "P", t, ((6, 7, 8), (7, 1, p), (8, 2, q)), (6, 7, 8), (0,), 3)
        if t != "Z":
            for c in range(4, 3 + ROOT[t]):
                extra = tuple(v for v in range(4, 3 + ROOT[t]) if v != c)
                yield ("P", "P", t, ((6, 7, 8), (7, 1, 3), (8, 2, 3)), (6, 7, 8), extra, c)


def mask(P):
    return sum(1 << i for i in P)


def projection(a, where):
    return sum((1 << j) for j, i in enumerate(where) if a & (1 << i))


@cache
def link_choices(op):
    z, u, t, links, root, extra, c = op
    L = list(map(mask, links))
    W = sorted(set().union(*map(set, links)))
    ans = {}
    for a, b in product(range(1 << ROOT[u]), range(1 << ROOT[t])):
        X = a | (b << 3)
        # If both children include the shared point, there is one more slot.
        cost = 1 + int(c is not None and a & 1 and X & (1 << c) != 0)
        ws = [
            mask(s) for s in combinations(W, cost) if all((X | mask(s)) & edge for edge in L)
        ]
        # When two leaves merge, retain their union at position 0.
        ans[a, b] = [w | X | int(c == 3 and bool(b & 1)) for w in ws]
    return ans


def combine(op, A, B):
    T, u, t, links, root, extra, c = op
    p = ROOT[t]
    L = link_choices(op)
    r = ROOT[T]
    a, U = A
    b, V = B
    for s in range(1 << len(extra)):
        where = root + tuple(w for i, w in enumerate(extra) if s >> i & 1)
        if len(where) - r + a + b > limit:
            continue
        S = []
        for x, y in product(U, V):
            z = (x >> ROOT[u]) | (y >> p) << a
            for w in L[x & ((1 << ROOT[u]) - 1), y & ((1 << p) - 1)]:
                S.append(projection(w, where) | (z << len(where)))
        yield T, len(where) - r + a + b, top(S)


def sub(m):
    s = m
    while True:
        yield s
        if not s:
            break
        s = (s - 1) & m


@cache
def downsets(U):
    return sum(1 << v for v in {q for u in U for q in sub(u)})


@cache
def maps(n, r):
    return [
        tuple(mask(a[i] for i in range(r + n) if q >> i & 1) for q in range(1 << (r + n)))
        for a in (tuple(range(r)) + roll for roll in permutations(range(r, n + r)))
    ]


def harder(U, V, n, r):
    # Returns true if a relabelled U implies V contains its guarantees.
    w = downsets(V)
    v = downsets(U)
    if v & w == v:
        return True
    if v.bit_count() > w.bit_count():
        return False
    if n < 2:
        return False
    # Permute ordinary marks. No root permutation is required.
    return any(all((w >> p[x]) & 1 for x in U) for p in maps(n, r))


def check(T, n, U):
    m = ROOT[T] + n
    for i in range(m):
        if not any(v >> i & 1 for v in U):
            raise ValueError((T, n, U, "missing", i))
    for i, j in combinations(range(m), 2):
        if i == 0 and j < ROOT[T]:
            continue
        if not any(v >> i & 1 and v >> j & 1 for v in U):
            raise ValueError((T, n, U, "bad pair", i, j))
    if T == "Z" or m < 5:
        return
    for a, b, c, d in combinations([1 << i for i in range(m)], 4):
        for u, v in [(a | b, c | d), (a | c, b | d), (a | d, b | c)]:
            ok = 0
            for t in U:
                if t & u and t & v:
                    ok |= t
            missed = ((1 << m) - 1) & ~((u | v) & ~1) & ~ok
            if missed.bit_count() >= 2:
                raise ValueError((T, n, U, "two pairs", u, v, missed))


def start():
    for E in TENS:
        k, C = covers(E)
        assert k == 4
        for v in (2, 4):
            (pair,) = [e ^ v for e in E if e & v and not e & 1]
            assert any(t & (pair | 1) == (pair | 1) for t in C)
        V = [v for v in boundary(E) if v > 4]
        for n in range(min(limit, len(V)) + 1):
            for P in combinations(V, n):
                yield (
                    "P",
                    n,
                    top((c & 7) | sum(8 << i for i, p in enumerate(P) if c & p) for c in C),
                )


def closure():
    db = defaultdict(set)
    done = set()
    npass = 0

    def keep(T, n, U, z=()):
        nonlocal npass
        V = db[T, n]
        if U in V or any(harder(w, U, n, ROOT[T]) for w in V):
            return
        try:
            check(T, n, U)
        except ValueError:
            print("from", z, flush=True)
            raise
        for w in list(V):
            if harder(U, w, n, ROOT[T]):
                V.remove(w)
        V.add(U)
        npass += 1

    for t, n, U in start():
        keep(t, n, U)
    while True:
        base = npass
        for op in operations():
            for a in range(limit + 1):
                for b in range(limit + 1 - a):
                    for U, V in product(db[op[1], a], db[op[2], b]):
                        key = (op, a, b, U, V)
                        if key in done:
                            continue
                        done.add(key)
                        for t, n, W in combine(op, (a, U), (b, V)):
                            keep(t, n, W, key)
        if npass == base:
            break
    return db


if __name__ == "__main__":
    records = closure()
    count = {t: [len(records[t, n]) for n in range(limit + 1)] for t in ROOT}
    assert count == {
        "P": [1, 1, 3, 5, 7, 2, 55],
        "R": [1, 1, 1, 1, 3, 6, 29],
        "Z": [1, 1, 1, 2, 5, 14, 56],
    }
    print("Prescription records by number of ordinary marks", count)
