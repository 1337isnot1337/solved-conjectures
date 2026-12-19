"""Finite cases for the degree-three bound. Use Python 3.12+ with assertions."""

from collections import Counter
from functools import cache, reduce
from itertools import combinations, product
from itertools import combinations_with_replacement as cwr
from operator import or_

from check_leaf import COLORS, TRIPLES, matchings, options, supports

from check_thirty_three import (
    SINGLE,
    TENS,
    allowed,
    bits,
    boundary,
    covers,
    degree,
    first,
    incompatible,
    normalize,
    pairs,
)


def four_colours():
    total = 0
    for sets in supports():
        for M in product(*(matchings(*s) for s in sets)):
            link_pairs = {e for m in M for e in m}
            if len(link_pairs) != 8:
                continue
            counts = Counter(x for e in link_pairs for x in e)
            # All four additions must create F. No marked exception.
            choices = [set(options(t, M, link_pairs, counts)) - {None} for t in TRIPLES]
            for caps in product(*choices):
                spokes = [(1 << k) + (1 << a) + (1 << b) for k in COLORS for a, b in M[k]]
                H = tuple(spokes) + tuple(set(caps) - {0})
                if not allowed(H):
                    continue
                assert len(H) == 8 and len(degree(H)) == 10
                P = [v for v, d in degree(H).items() if v > 8 and d < 3]
                assert len(P) == 2

                def costs(edges):
                    return tuple(
                        covers(tuple(e for e in edges if not e & p))[0]
                        for p in (0, *P, sum(P))
                    )

                for x in (1, 2, 4, 8):
                    K = tuple(e for e in H if not e & x)
                    assert len(K) == 6
                    target = costs(K)
                    assert any(costs(tuple(g for g in K if g != f)) == target for f in K)
                total += 1
    covers.cache_clear()
    assert total == 6
    print("Unmarked four-colour patterns", total)


# A leaf may be used twice. Unused ordinary contacts are denoted -2.
def conflict(t, p, q):
    if min(p, q) < 0 or p == q:
        return False
    if t == "S":
        return True
    return p // 3 == q // 3 and min(p, q) % 3 == 0


def lim(t, v):
    return 2 if t == "S" or v % 3 == 0 else 1


def labels(t):
    return range(9 if t == "Q" else 3)


@cache
def opts(t, A):
    if t == "S" and max(A) > 1:
        return []
    L = labels(t)
    O = []
    for B in product(
        *(list(L) + ([] if t == "S" else [-2]) if a == 1 else [-2] if a else [-1] for a in A)
    ):
        if B[0] >= 0 and B[0] == B[1]:
            continue
        if any(B.count(p) > lim(t, p) for p in L):
            continue
        O.append(B)
    return O


def three_links(types):
    # P permits one incompatibility path, Q three, S is a single edge.
    count = 0
    for a, b in cwr(cwr(range(3), 2), 2):
        for c in cwr(range(3), 3):
            E = (a, b, c)
            A = {p for p in product(*E) if len(set(p)) > 1}
            if not any(len(set(q)) == 3 for q in A):
                continue
            for B in product(
                *(opts(t, tuple(e.count(i) for e in E)) for i, t in enumerate(types))
            ):
                count += 1
                # Surviving candidates for the other members of U.
                U = [
                    {v for v in labels(t) if z.count(v) < lim(t, v)} for t, z in zip(types, B)
                ]
                for P in A:
                    if any(
                        P[i] == P[j] and conflict(types[P[i]], B[P[i]][i], B[P[j]][j])
                        for i, j in combinations(range(3), 2)
                    ):
                        continue
                    for i, t in enumerate(types):
                        if P.count(i) == 0:
                            U[i] = set()
                        if P.count(i) == 1:
                            U[i] = {v for v in U[i] if conflict(t, v, B[i][P.index(i)])}
                m = sum(map(len, U))
                # A pair cannot lie entirely inside a single edge.
                if m < 2 or types[2] == "S" and not U[0] and not U[1]:
                    continue
                if m == 2 and not any(
                    lim(t, v) == 2 and v not in z for t, z, u in zip(types, B, U) for v in u
                ):
                    continue
                if any(
                    not u
                    and (
                        z.count(-1) >= 2
                        or z.count(-1) == 1
                        and not conflict(t, *(v for v in z if v != -1))
                    )
                    for t, z, u in zip(types, B, U)
                ):
                    continue
                raise AssertionError((E, B, U))
    return count


def glued(A, B):
    # Use every leaf, including the second leaf of a slack-four input.
    for x, dx in degree(A).items():
        if dx != 1:
            continue
        n = max(degree(A)).bit_length()
        a = reduce(or_, (c for c in covers(A)[1] if c & x))
        for y in boundary(B):
            if not any(incompatible(B, y, r) for r in boundary(B)):
                continue

            def attach(e):
                return ((e & ~y) << n) | (x if e & y else 0)

            L = A + tuple(attach(e) for e in B)
            b = attach(reduce(or_, (c for c in covers(B)[1] if c & y)))
            W = [v for v in boundary(L) if not v & (a | b)]
            z = max(degree(L)) << 1
            for P, Q in combinations(pairs(L, W), 2):
                J = L + (7 * z, 2 * z | P, 4 * z | Q)
                if allowed(J):
                    yield normalize(J)


def join(A, B, split=False):
    for G, H in ((A, B), (B, A)):
        yield from first(G, H)
        yield from glued(G, H)
        if split:
            yield from first(G, H, True)


def trees():
    for T in TENS:
        for U in TENS:
            for A in join(T, U, True):
                yield from join(A, SINGLE)
        for A in join(T, SINGLE, True):
            for U in TENS:
                yield from join(A, U)
                covers.cache_clear()


def last(H):
    d = degree(H)
    W = boundary(H)
    leaves = [x for x in W if d[x] == 1]
    if not leaves or len(leaves) > 2:
        return None
    t, C = covers(H)
    if t != 11:
        return None
    C = sorted(C)
    nz = {x: int("".join("1" if c & x else "0" for c in C), 2) for x in W}
    P = {p: nz[x] | nz[y] for p in pairs(H, W) for x, y in [tuple(bits(p))]}
    # A failed third pair would require two additional positions that
    # were both impossible after hitting the first two pairs.
    broken = 0
    x = leaves[0]
    L = sum(leaves)
    B = max(d) * 2
    for p in P:
        if not p & x:
            continue
        for q in P:
            if p & q:
                continue
            Z = P[p] & P[q]
            u = [v for v in W if not v & (p | q) and not Z & nz[v]]
            for i, j in combinations(u, 2):
                if i | j not in P or L & ~(p | q | i | j):
                    continue
                broken += 1
                assert not allowed(H + (B | p, B | q, B | i | j)), (H, p, q, i | j)
    return len(leaves), broken


if __name__ == "__main__":
    four_colours()
    n, m = three_links("PPQ"), three_links("PPS")
    assert (n, m) == (721754, 36960)
    print("Three links, path and single-edge options", n, m)
    checked = Counter()
    seen = set()
    for H in trees():
        if H in seen:
            continue
        seen.add(H)
        assert (len(degree(H)), len(H)) == (27, 21)
        checked[last(H)] += 1
        covers.cache_clear()
    assert None not in checked and len(seen) == 4984
    assert sum(v for (leaves, _), v in checked.items() if leaves == 1) == 3232
    print("Final inputs by leaves and missed ordered choices", checked)
