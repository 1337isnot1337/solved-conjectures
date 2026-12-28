#!/usr/bin/env python3
"""Finite checks for COLLAPSE.md.

The script carries out the collapses of Theorem A for random chordal graphs and
those of Theorem B for random 2-collapsible complexes, and tests at every step
that the step is an elementary collapse of the claimed size. Faces are bitmasks.
Every failure raises an exception, also under python3 -O. The checks illustrate
the proofs and replace nothing in them.
"""
import itertools
import random


class CheckFailed(Exception):
    pass


def need(ok, text):
    if not ok:
        raise CheckFailed(text)


def size(x):
    return bin(x).count("1")


def bits(x):
    return [i for i in range(x.bit_length()) if x >> i & 1]


def subsets(m):
    s = m
    while True:
        yield s
        if s == 0:
            return
        s = (s - 1) & m


FULL_SIZE = {}


def collapse(X, a, bound):
    """Remove all faces containing a. Must be an elementary bound-collapse."""
    above = {f for f in X if f & a == a}
    need(a in above, "the face is present")
    top = max(above, key=size)
    need(all(f & top == f for f in above), "unique maximal face")
    need(len(above) == 1 << (size(top) - size(a)), "the whole interval is present")
    need(size(a) <= bound, ("size of the face", size(a), bound))
    if size(a) == bound:
        FULL_SIZE[bound] = FULL_SIZE.get(bound, 0) + 1
    X -= above


def tolerance(K, n, t):
    T = set(K)
    for _ in range(t):
        T |= {f | 1 << v for f in T for v in range(n)}
    return T


def cliques(adj, vertices):
    out = {0}
    for v in bits(vertices):
        out |= {c | 1 << v for c in out if c & adj[v] == c}
    return out


def random_chordal(n, rng):
    """Adjacency masks and an order in which every vertex is simplicial among
    the later ones. The last points may be no vertices."""
    m = rng.randint(max(1, n - 2), n)
    adj = [0] * n
    order = list(range(m))
    rng.shuffle(order)
    placed = 0
    for v in order:
        old = [c for c in cliques(adj, placed)]
        big = max(rng.sample(old, min(len(old), rng.randint(1, 4))), key=size)
        adj[v] = big
        for u in bits(big):
            adj[u] |= 1 << v
        placed |= 1 << v
    return adj, order[::-1], placed


def serves(alpha, B, adj):
    """A matching of B into alpha along pairs that are not adjacent."""
    match = {}

    def augment(b, seen):
        for x in bits(alpha & ~adj[b]):
            if x not in seen:
                seen.add(x)
                if x not in match or augment(match[x], seen):
                    match[x] = b
                    return True
        return False
    return all(augment(b, set()) for b in bits(B))


def theorem_a(n, t, rng):
    adj, order, vertices = random_chordal(n, rng)
    full = (1 << n) - 1
    K = cliques(adj, vertices)
    X = tolerance(K, n, t)
    left = vertices
    for step, v in enumerate(order):
        N = adj[v] & left
        rest = full & ~N & ~(1 << v)
        after = left & ~(1 << v)
        target = tolerance(cliques(adj, after), n, t)
        for M in (m for m in subsets(rest) if size(m) == t):
            w = [u for u in order[step + 1:][::-1] if M >> u & 1]
            blocks = []
            for i, u in enumerate(w):
                Q = adj[u] & sum(1 << z for z in w[:i])
                need(all(adj[x] >> y & 1 for x, y in itertools.combinations(bits(Q), 2)),
                     "earlier neighbours form a clique")
                blocks.append(Q | 1 << u)
            codes = set()
            for nu in subsets(N):
                if not all(serves(nu, B, adj) for B in blocks):
                    need(1 << v | M | nu in target, "Step 1, kept face")
                    continue
                need(1 << v | M | nu in X and 1 << v | M | nu not in target,
                     "Step 1, removed face")
                alpha, code = 0, []
                for B in blocks:
                    if serves(alpha, B, adj):
                        code.append(-1)
                        continue
                    good = [x for x in bits(nu & ~alpha) if serves(alpha | 1 << x, B, adj)]
                    need(good, "exchange property")
                    code.append(good[0])
                    alpha |= 1 << good[0]
                codes.add((tuple(code), alpha))
            for code, alpha in sorted(codes):
                collapse(X, 1 << v | M | alpha, 2 * t + 1)
        need(X == target, "T_t(K') remains")
        left = after
    need(all(size(f) <= t for f in X), "the last complex has small faces")
    return len(order)


def two_collapse(K, rng):
    """A random greedy sequence of elementary 2-collapses to the void complex,
    as pairs (free face, maximal face), or None."""
    X, seq = set(K), []
    while X:
        free = []
        for a in X:
            if size(a) <= 2:
                above = [f for f in X if f & a == a]
                top = max(above, key=size)
                if len(above) == 1 << (size(top) - size(a)):
                    free.append((a, top))
        if not free:
            return None
        a, top = rng.choice(free)
        seq.append((a, top))
        X -= {f for f in X if f & a == a}
    return seq


def theorem_b(n, rng):
    facets = [sum(1 << v for v in rng.sample(range(n), rng.randint(1, n - 1)))
              for _ in range(rng.randint(2, 6))]
    K = {s for f in facets for s in subsets(f)}
    seq = two_collapse(K, rng)
    if seq is None:
        return False
    X = tolerance(K, n, 1)
    for sigma, tau in seq:
        after = {f for f in K if f & sigma != sigma}
        U = tau & ~sigma
        outside = [z for z in range(n) if not tau >> z & 1]
        for z in outside:
            if sigma == 0:
                collapse(X, 1 << z, 5)
                continue
            Z = {nu for nu in subsets(U)
                 if any(sigma & ~(1 << s) | 1 << z | nu in K for s in bits(sigma))}
            base = sigma | 1 << z
            if not Z:
                collapse(X, base, 5)
                continue
            left = 0
            for u in bits(U):
                if 1 << u in Z:
                    left |= 1 << u
                else:
                    collapse(X, base | 1 << u, 5)
            adj = {u: sum(1 << x for x in bits(left) if x != u and (1 << u | 1 << x) in Z)
                   for u in bits(left)}
            while left:
                simp = [u for u in bits(left)
                        if all(adj[x] >> y & 1 for x, y in
                               itertools.combinations(bits(adj[u] & left), 2))]
                need(simp, "the graph of Z_z is chordal")
                u = simp[0]
                left &= ~(1 << u)
                for x in bits(left & ~adj[u]):
                    collapse(X, base | 1 << u | 1 << x, 5)
        if sigma == 0:
            collapse(X, 0, 5)
        need(X == tolerance(after, n, 1), "T_1(K') remains")
        K = after
    need(not X, "void complex at the end")
    return True


def main():
    rng = random.Random(20261227)
    done = {}
    for t, n, count in ((1, 7, 400), (2, 7, 400), (3, 8, 300), (4, 9, 200), (4, 10, 60)):
        for _ in range(count):
            theorem_a(n, t, rng)
            done[t] = done.get(t, 0) + 1
    print("Theorem A, random chordal graphs by t:", done)
    print("collapses of the full size 2t+1, by size:", dict(sorted(FULL_SIZE.items())))
    FULL_SIZE.clear()
    good = sum(theorem_b(rng.choice((5, 6, 7)), rng) for _ in range(1500))
    need(good >= 500, "enough 2-collapsible samples")
    print("Theorem B, random 2-collapsible complexes:", good,
          "with", FULL_SIZE.get(5, 0), "collapses of size 5")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
