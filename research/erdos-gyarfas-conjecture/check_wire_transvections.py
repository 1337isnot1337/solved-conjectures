"""Compare polynomial support to direct red circuit tracing, without a CAS."""

from itertools import combinations, product
from random import Random


# Polynomials over GF(2), one integer per monomial. Four bits for
# each exponent suffice here since every test has at most eight wires.
def multiply(f, g):
    ans = set()
    for a in f:
        for b in g:
            ans.symmetric_difference_update((a + b,))
    return ans


def matchings(V):
    if not V:
        yield ()
    else:
        for b in V[1:]:
            for m in matchings([v for v in V[1:] if v != b]):
                yield ((V[0], b),) + m


def circuit(edges):
    adj = {}
    for a, b in edges:
        adj.setdefault(a, []).append(b)
        adj.setdefault(b, []).append(a)
    if not all(len(ns) == 2 for ns in adj.values()):
        return False
    todo = [next(iter(adj))]
    seen = set()
    while todo:
        v = todo.pop()
        if v not in seen:
            todo.extend(adj[v])
            seen.add(v)
    return len(seen) == len(adj)


def polynomial(n, links, candidates):
    # Form T, then each off-diagonal entry of T^t W T.
    T = [[{0} if v == j else set() for j in range(n)] for v in range(n)]
    for i, (a, b) in enumerate(links):
        for j in range(n):
            T[b][j] ^= {x + (1 << (4 * i)) for x in T[a][j]}
    K = {}
    for a, b in combinations(range(n), 2):
        K[a, b] = set()
        for v in range(n):
            for w in (v, v ^ 1):
                var = len(links) + (v if v == w else n + v // 2)
                K[a, b] ^= {x + (1 << (4 * var)) for x in multiply(T[v][a], T[w][b])}
    ans = set()
    for P in candidates:
        p = {0}
        for a, b in P:
            p = multiply(p, K[a, b])
        ans ^= p
    return ans


def physical(J, n, links, mask):
    # Each inserted passage is contracted to a new vertex. Each
    # retained wire segment becomes one edge. Keep every J edge.
    edges = list(J)
    ends = list(range(n))
    for e, (a, b) in enumerate(links):
        if mask >> e & 1:
            for v in (a, b):
                if ends[v] is None:
                    ends[v] = n + e
                else:
                    edges.append((ends[v], n + e))
                    ends[v] = None
    for a in range(0, n, 2):
        if (ends[a] is None) != (ends[a + 1] is None):
            return False
        if ends[a] is not None:
            edges.append((ends[a], ends[a + 1]))
    return circuit(edges)


def growth(J, n, links):
    states = set()
    for a, b in J:
        states.update((1 << a, 1 << b, (1 << a) + (1 << b)))
    for a, b in links:
        states |= {s ^ (1 << j) for i, j in ((a, b), (b, a))
                   for s in states if s >> i & 1}
    return any(all((s >> i & 3) in (0, 3) for i in range(0, n, 2)) for s in states)


def check():
    random = Random(93)
    diagrams = directions = terms = hits = growth_hits = 0
    for n in (4, 6, 8):
        J = [(i, (i+1) % n) for i in range(1, n, 2)]
        candidates = [p for p in matchings(list(range(n))) if circuit(J + list(p))]
        pairs = [(a, b) for a, b in combinations(range(n), 2) if a // 2 != b // 2]
        cases = product(pairs, repeat=3) if n == 4 else (
            random.choices(pairs, k=4) for _ in range(40))
        for links in cases:
            diagrams += 1
            m = len(links)
            direct = {s for s in range(1 << m) if physical(J, n, links, s)}
            seen = set()
            constant = sum(1 << (4 * (m + n + i)) for i in range(n // 2))
            for order in product((False, True), repeat=m):
                oriented = [e[::-1] if rev else e for e, rev in zip(links, order)]
                H = polynomial(n, oriented, candidates)
                directions += 1
                terms += len(H)
                assert constant in H
                for term in H - {constant}:
                    degrees = [term >> (4 * i) & 15 for i in range(m)]
                    assert max(degrees) <= 2
                    active = sum((d % 2) << i for i, d in enumerate(degrees))
                    assert active and active in direct
                    if max(degrees) == 1:
                        seen.add(active)
            assert seen == direct - {0}
            hits += bool(seen)
            if growth(J, n, links):
                assert seen
                growth_hits += 1
    print("diagrams, direction lists, terms", diagrams, directions, terms)
    print("nonempty successful diagrams, growth witnesses", hits, growth_hits)


if __name__ == "__main__":
    check()
