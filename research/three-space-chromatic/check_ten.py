"""Finite checks for Sections 5–7 of ten.md and the proofs on three-spheres. No external modules required.

Graphs are generated with repetitions up to isomorphism. Case counts refer to
this generator, not to isomorphism classes. They include all possible degrees
of a distinguished vertex, in a fixed cyclic order of its neighbours.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product


def require(test, witness):
    if not test:
        raise ValueError(witness)


def check_forgetting():
    """One bit per label models two possible signs at a fixed point."""
    counts = Counter()
    for bits in product((1, 2), repeat=3):
        rows = list(product(*(range(n) for n in bits)))
        for active in range(1 << len(rows)):
            if all(
                all(
                    sum((active >> k) & 1 for k, row in enumerate(rows)
                        if (row[i], row[j]) == pair) % 2 == 0
                    for pair in product(range(bits[i]), range(bits[j]))
                )
                for i, j in combinations(range(3), 2)
            ):
                counts[bits] += 1
                if active:
                    require(bits == (2, 2, 2) and active == 255, (bits, active))
    # A nonzero example really does appear if all three cuts are allowed.
    require(counts == Counter({b: 1 + (b == (2, 2, 2)) for b in product((1, 2), repeat=3)}),
            counts)


def graphs(n):
    # Pick vertex 0. Its link is 2-regular of girth at least four.
    # It cannot use all remaining vertices, since every link edge needs
    # a common neighbour besides 0 and the link is triangle-free.
    # Thus its size d is at most 7, giving one cycle.
    for d in range(4, n - 1):
        ring = [(i + 1, (i + 1) % d + 1) for i in range(d)]
        outside = range(d + 1, n)
        extra = list(combinations(outside, 2))
        # Relabel the outside vertices in order of their incidence masks.
        for masks in combinations_with_replacement(range(1 << d), len(outside)):
            if any(sum((m >> (i - 1) & 1) & (m >> (j - 1) & 1)
                       for m in masks) != 1 for i, j in ring):
                continue
            edges = ring + [(0, i + 1) for i in range(d)]
            edges += [(i + 1, v) for v, mask in zip(outside, masks)
                      for i in range(d) if mask >> i & 1]
            for chosen in range(1 << len(extra)):
                es = edges + [e for k, e in enumerate(extra) if chosen >> k & 1]
                adj = [set() for _ in range(n)]
                for i, j in es:
                    adj[i].add(j)
                    adj[j].add(i)
                if min(map(len, adj)) < 4:
                    continue
                if any(len(adj[i] & adj[j]) != 2 for i, j in es):
                    continue
                if any(adj[i] & adj[j] & adj[k] for i, j in es for k in adj[i] & adj[j]):
                    continue
                faces = {frozenset((i, j, k)) for i, j in es for k in adj[i] & adj[j]}
                # A minimal cycle has connected face adjacency through edges.
                seen = {next(iter(faces))}
                while True:
                    more = {f for f in faces if any(len(f & g) == 2 for g in seen)}
                    if more <= seen:
                        break
                    seen.update(more)
                if seen == faces:
                    yield adj, faces


def check_geometry():
    b = Q(1, 2)
    rho2 = 1 - b * b
    u_dot = 1 - 1 / (2 * rho2)
    circle2 = rho2 * (1 - u_dot**2)
    require((rho2, u_dot, circle2) == (Q(3, 4), Q(1, 3), Q(2, 3)), circle2)
    require(1 - 1 / (2 * circle2) == Q(1, 4), "circle step")
    require(1 - Q(6, 5)**2 / 2 - Q(1, 4) == Q(3, 100), "cap projection")
    h2 = (1 + 2 * u_dot) / 3
    require(h2 == Q(5, 9), "inradius")
    sqrt3, sqrt5 = Q(26, 15), Q(9, 4)
    require(sqrt3**2 > 3 and sqrt5**2 > 5, "root bounds")
    bound = 3 * sqrt3 / 16 * (1 / h2 - 1) * (3 + h2 * sqrt5 / 3)
    require(bound < Q(89, 100), bound)
    # pi > 24 sin(pi/24), with cos(pi/12) = (sqrt(6) + sqrt(2))/4.
    sqrt6, sqrt2 = Q(24495, 10000), Q(14143, 10000)
    require(sqrt6**2 > 6 and sqrt2**2 > 2, "half angle")
    lower2 = 288 * (1 - (sqrt6 + sqrt2) / 4)
    require((14 * Q(89, 100))**2 < 16 * lower2, lower2)
    for n in range(4, 9):
        require(n * (n - 4) < 2 * (3 * n - 6), n)
    print("Checked the curved-shell constants. Face area bound:", bound)


def check_shell():
    stats = Counter()
    splits = 0
    for n in range(4, 10):
        for adj, faces in graphs(n):
            stats[n, len(faces)] += 1
            require(n >= 6 and len(faces) <= 14 and 2 * len(faces) // 3 <= 9, (n, faces))
            if n == 6:
                require(len(faces) == 8 and all(len(a) == 4 for a in adj), faces)
                continue
            # A label on both lists alone accounts for all incident faces.
            for i in range(n):
                require(sum(i in f for f in faces) >= 4, (i, faces))
            # Otherwise test all disjoint nonempty lists omitting <=2 vertices.
            vertices = set(range(n))
            for k in range(3):
                for missed in combinations(vertices, k):
                    left = vertices.difference(missed)
                    for s in range(1, len(left)):
                        for a in combinations(left, s):
                            first = set(a)
                            second = left - first
                            mixed = sum(bool(f & first) and bool(f & second) for f in faces)
                            require(mixed >= 3, (first, second, faces))
                            if mixed == 3:
                                require(min(s, len(second)) == 1, (first, second, faces))
                            splits += 1
    require(stats == Counter({(6, 8): 1, (7, 10): 3, (8, 12): 12, (9, 14): 54}), stats)
    require(splits == 435474, splits)
    print("Generated graph cases by (vertices, triangles):", dict(sorted(stats.items())))
    print("Checked the sign projections and", splits, "ordered splits, including singleton sides.")


if __name__ == "__main__":
    check_forgetting()
    check_geometry()
    check_shell()
