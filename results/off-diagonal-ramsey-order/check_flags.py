"""Small exact checks for the two bounds on ordered flag streams.

Use Python 3 with assertions enabled. These are diagnostics for identities
and directions in the proofs. They do not test the asymptotic conclusions.
"""

from itertools import combinations, product
from random import Random

from check_projection import dot, normalized, points, spaces


def edge(earlier, later, q):
    a, b = earlier
    c, y = later
    return dot(a, y, q) == 0 and dot(c, b, q) != 0


def section(basis, q):
    """The projective points in a vector subspace from a row basis."""
    return frozenset(
        tuple(sum(u*v for u, v in zip(col, coefs)) % q for col in zip(*basis))
        for coefs in points(len(basis)-1, q)
    )


def restriction(d, q, rng):
    ambient = list(points(d, q))
    flags = [(a, b) for a in ambient for b in ambient if dot(a, b, q) == 0]
    sample = [rng.choice(flags) for _ in range(100)] + [flags[0]]*3
    pairs = 0
    for rank in (2, 3):
        options = list(spaces(d, q, rank))
        for basis in rng.sample(options, min(40, len(options))):
            coords = dict(zip(
                (tuple(sum(c*v for c, v in zip(cs, col)) % q for col in zip(*basis))
                 for cs in points(rank-1, q)), points(rank-1, q)))
            assert set(coords) == section(basis, q)
            kept = []
            for a, b in sample:
                y = tuple(dot(row, b, q) for row in basis)
                if a in coords and any(y):
                    new = (coords[a], normalized(y, q))
                    assert dot(*new, q) == 0
                    kept.append(((a, b), new))
            for (f, u), (g, v) in combinations(kept, 2):
                assert edge(f, g, q) == edge(u, v, q)
                assert edge(g, f, q) == edge(v, u, q)
                if rank == 2:
                    assert not edge(u, v, q) and not edge(v, u, q)
                pairs += 1
    assert pairs
    # Recompute the coordinates in each terminal hyperplane explicitly.
    by_normal = {}
    for basis in spaces(d, q, d):
        normal = next(u for u in ambient if all(dot(row, u, q) == 0 for row in basis))
        by_normal[normal] = basis
    adjacencies = 0
    for j, terminal in enumerate(sample):
        basis = by_normal[terminal[1]]
        pivot = [row.index(1) for row in basis]
        projected = []
        for a, b in sample[:j]:
            if not edge((a, b), terminal, q):
                continue
            assert b != terminal[1]
            u = tuple(a[i] for i in pivot)
            y = tuple(dot(row, b, q) for row in basis)
            assert any(y) and any(u) and dot(u, y, q) == 0
            projected.append(((a, b), (u, y)))
        for (f, u), (g, v) in combinations(projected, 2):
            assert edge(f, g, q) == edge(u, v, q)
            assert edge(g, f, q) == edge(v, u, q)
            adjacencies += 1
    assert adjacencies
    print("in-neighborhood pairs", adjacencies)
    return pairs


def plane(q, rng):
    pts = list(points(2, q))
    n = len(pts)
    lines = [set(i for i, x in enumerate(pts) if dot(x, b, q) == 0) for b in pts]
    assert all(len(h) == q+1 for h in lines)
    assert all(len(h & g) == 1 for h, g in combinations(lines, 2))
    thinnings = triangles = 0
    for step in range(10):
        r = 1 + step % 4
        groups = [rng.choices(sorted(h), k=r) for h in lines]
        weights = [sum(g.count(a) for g in groups) for a in range(n)]
        hits = [sum(weights[a] for a in h) for h in lines]
        w = sum(weights)
        assert sum((n*t-(q+1)*w)**2 for t in hits) == q*n*(n*sum(
            z*z for z in weights)-w*w)
        # Cauchy bound for incidences at every richness threshold.
        family = lines[step % n::2]
        degrees = [sum(i in h for h in family) for i in range(n)]
        for cutoff in range(1, q+2):
            rich = [k for k in degrees if k >= cutoff]
            assert max(0, sum(rich)-len(family))**2 <= len(family)*len(rich)**2
        # The group matrix discards duplicates, unlike the variance test.
        b = [[len(set(groups[i]) & lines[j]) + len(set(groups[j]) & lines[i])
              for j in range(n)] for i in range(n)]
        assert sum(z*z for row in b for z in row) <= 4*n*r*r*(q+1)
        tri = sum(bool(b[i][j] and b[j][k] and b[k][i])
                  for i, j, k in combinations(range(n), 3))
        trace = sum(b[i][j]*b[j][k]*b[k][i] for i, j, k in product(range(n), repeat=3))
        assert 6*tri <= trace
        triangles += tri
        order = rng.sample(range(n), n)
        chosen = []
        for i in order:
            if all(b[i][j] == 0 for j in chosen) and len(chosen) < 8:
                chosen.append(i)
        late = [(pts[a], pts[i]) for i in chosen for a in groups[i]]
        assert not any(edge(f, g, q) for f, g in combinations(late, 2))
        early = [rng.choices(sorted(h), k=2) for h in lines]
        masks = [sum(1 << j for j, i in enumerate(chosen) if lines[i].intersection(g))
                 for g in early]
        totals = []
        for bits in range(1 << len(chosen)):
            totals.append(sum(mask & bits == 0 for mask in masks))
            for i, mask in enumerate(masks):
                if mask & bits:
                    continue
                for a in early[i]:
                    for j, line in enumerate(chosen):
                        if bits & (1 << j):
                            assert all(not edge((pts[a], pts[i]), (pts[x], pts[line]), q)
                                       for x in groups[line])
        assert sum(totals) == sum(2**(len(chosen)-m.bit_count()) for m in masks)
        # Jensen after clearing denominators and raising to the nth power.
        assert sum(totals)**n * 2**sum(m.bit_count() for m in masks) >= (len(totals)*n)**n
        thinnings += len(totals)
    return thinnings, triangles


def labels(d, q, r, rng):
    ambient = list(points(d, q))
    options = list(spaces(d, q, r))
    rectangles = []
    for basis in rng.sample(options, min(len(options), 40)):
        V = section(basis, q)
        U = frozenset(x for x in ambient if all(dot(x, b, q) == 0 for b in basis))
        assert len(V)*len(U) <= 4*q**(d-1)
        rectangles.append((U, V))
    # Endpoint conditionals uniform on the respective core. Every test
    # outside the annihilator has failure probability at least 1/2.
    strict = 0
    for (Ai, Vi), (Uj, Bj) in product(rectangles, repeat=2):
        conflict = sum(dot(c, b, q) != 0 for c in Uj for b in Vi)
        assert (not conflict) == (Vi == Bj)
        if not conflict:
            continue
        assert 4*conflict >= len(Uj)*len(Vi)
        strict += sum(dot(a, y, q) == 0 for a in Ai for y in Bj)
    # Unequal marginals on the same labels. Enumerate all colorings.
    x = (1, 2, 1, 2, 1, 1, 1, 1)
    y = x[::-1]
    masses = [(sum(a*t for a, t in zip(x, c)), sum(b*(1-t) for b, t in zip(y, c)))
              for c in product((0, 1), repeat=len(x))]
    for side, law in enumerate((x, y)):
        assert sum((2*p[side]-sum(law))**2 for p in masses) == len(masses)*sum(
            t*t for t in law)
    assert any(3*a >= sum(x) and 3*b >= sum(y) for a, b in masses)
    assert strict
    return strict


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    rng = Random(1531)
    # The order of the flags matters. Swapping endpoints and reversing
    # the order, together, should preserve the conflict.
    f = ((1, 0, 0), (0, 1, 0))
    g = ((0, 1, 0), (0, 0, 1))
    assert edge(f, g, 2) and not edge(g, f, 2) and edge(g[::-1], f[::-1], 2)
    for q in (2, 3, 5, 7):
        print("plane, thinnings, triangles", q, *plane(q, rng))
    for d, q in product((3, 4), (2, 3)):
        print("dimension, q, retained pairs", d, q, restriction(d, q, rng))
        for r in range(2, d):
            print("rank, incident cross-label pairs", r, labels(d, q, r, rng))
