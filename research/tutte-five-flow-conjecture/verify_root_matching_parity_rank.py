"""Verify the physical projection rank and binary sumset reduction."""

from itertools import combinations
from random import Random


def span_basis(vectors):
    basis = {}
    for v in vectors:
        v = reduce_vector(v, basis)
        if v:
            basis[v.bit_length() - 1] = v
    return basis


def reduce_vector(v, basis):
    for i in sorted(basis, reverse=True):
        if v >> i & 1:
            v ^= basis[i]
    return v


def gain_sum(items):
    answer = 0
    for v in items:
        answer ^= v
    return answer


def graph_data(n, edges):
    adj = [[] for _ in range(n)]
    for e, v, w in edges:
        adj[v].append((w, e))
        adj[w].append((v, e))
    color = {}
    component = {}
    path = {}
    parts = []
    tree_edges = set()
    bipartite = True
    for v in range(n):
        if v in path:
            continue
        nodes = [v]
        color[v] = 0
        path[v] = 0
        for a in nodes:
            component[a] = len(parts)
            for w, e in adj[a]:
                if w not in path:
                    nodes.append(w)
                    path[w] = path[a] ^ (1 << e)
                    tree_edges.add(e)
                    color[w] = 1 - color[a]
                elif color[w] == color[a]:
                    bipartite = False
        parts.append(nodes)
    cycles = [path[v] ^ path[w] ^ (1 << e) for e, v, w in edges if e not in tree_edges]
    return parts, component, path, cycles, bipartite


def matchings(nodes, edges):
    if not nodes:
        yield 0
        return
    start = min(nodes)
    for e, v, w in edges:
        if start not in (v, w) or v not in nodes or w not in nodes:
            continue
        for other in matchings(nodes - {v, w}, edges):
            yield other | 1 << e


def check_cut(n, edges, bank, faces):
    physical = [(i, v, w) for i, (v, w) in enumerate(edges)]
    crossing = [(i, v, w) for i, v, w in physical if (bank >> v ^ bank >> w) & 1]
    parts, owner, path, cycles, _ = graph_data(n, crossing)
    trees = []
    for i, vertices in enumerate(parts):
        internal = sum(owner[v] == i for _, v, _ in crossing)
        if internal > len(vertices):
            return None
        if internal < len(vertices):
            trees.append(i)
    tree_set = set(trees)
    f = [(e, v, w) for e, v, w in crossing if owner[v] in tree_set]
    root = [(e, owner[v], owner[w]) for e, v, w in physical
            if owner[v] in tree_set and owner[w] in tree_set and owner[v] != owner[w]]
    pm = list(matchings(tree_set, root))
    if not pm:
        return None
    allowed = {i for m in pm for i in range(len(edges)) if m >> i & 1}
    h = [row for row in physical if row[0] in allowed]
    root = [row for row in root if row[0] in allowed]
    hparts, label, _, hcycles, _ = graph_data(n, h)
    p = [(e, label[v], label[w]) for e, v, w in f]
    _, _, _, pcycles, _ = graph_data(len(hparts), p)
    _, _, _, jcycles, bip = graph_data(len(parts), root)
    assert len(pcycles) == len(jcycles) - len(hcycles)
    stars = [sum(1 << e for e, u, w in physical if v in (u, w)) for v in range(n)]
    modulus = span_basis(stars + cycles)
    upper = span_basis(reduce_vector(c, modulus) for c in pcycles)
    def facial(v):
        return sum(((v & f).bit_count() % 2) << j for j, f in enumerate(faces))
    facial_modulus = span_basis(facial(g) for g in cycles)
    facial_rank = len(span_basis(reduce_vector(facial(c), facial_modulus) for c in pcycles))
    genus = 2 - n + len(edges) - len(faces)
    q = len(modulus) - (n - 1)
    assert 0 <= len(upper) - facial_rank <= genus - q + len(facial_modulus)
    gains = []
    for m in pm:
        difference = pm[0] ^ m
        gain = gain_sum(path[v] ^ path[w] for e, v, w in h if difference >> e & 1)
        gains.append(reduce_vector(gain, modulus))
    actual = span_basis(gains)
    assert all(reduce_vector(x, upper) == 0 for x in actual.values())
    if bip:
        assert len(actual) == len(upper)
    return bip, len(actual), len(upper)

def sumset(factors):
    attainable = {0}
    for a in factors:
        attainable = {x ^ v for x in attainable for v in a}
    return attainable


def check_factors(factors):
    support = sumset(factors)
    r = len(span_basis(support))
    assert any(sumset(chosen) == support for k in range(min(r, len(factors)) + 1)
               for chosen in combinations(factors, k))
    subspaces = {frozenset({0})}
    for v in support:
        subspaces |= {s | frozenset(z ^ v for z in s) for s in subspaces}
    # Test all proper subspaces generated in the ambient span, including subspaces
    # that need vectors which are sums of attainable labels.
    ambient = max(subspaces, key=len)
    for v in ambient:
        subspaces |= {s | frozenset(z ^ v for z in s) for s in subspaces}
    passes = all(sum(not a <= u for a in factors) >= r - (len(u).bit_length() - 1)
                 for u in subspaces)
    if passes:
        assert support == ambient


if __name__ == "__main__":
    cube = [(v, v ^ b) for v in range(8) for b in (1, 2, 4) if v < v ^ b]
    pairs = list(combinations(range(5), 2))
    petersen = [(i, j) for i, a in enumerate(pairs) for j, b in enumerate(pairs[:i])
                if set(a).isdisjoint(b)]
    totals = []
    for n, edges in ((8, cube), (10, petersen)):
        if n == 8:
            banks = [{v for v in range(8) if bool(v & bit) == sign}
                     for bit in (1, 2, 4) for sign in (False, True)]
        else:
            # A projective-plane embedding of the Petersen graph by six pentagons.
            banks = [(0, 1, 5, 8, 9), (0, 2, 6, 7, 8), (0, 3, 4, 7, 9),
                     (1, 2, 4, 6, 9), (1, 3, 5, 6, 7), (2, 3, 4, 5, 8)]
        faces = [sum(1 << i for i, (v, w) in enumerate(edges) if v in s and w in s)
                 for s in banks]
        assert all(sum(f >> i & 1 for f in faces) == 2 for i in range(len(edges)))
        assert len(span_basis(faces)) == len(faces) - 1
        checks = [value for mask in range(1 << n) if (value := check_cut(n, edges, mask, faces))]
        assert any(bip and r > 0 for bip, r, _ in checks)
        totals.append((len(checks), max(r for _, r, _ in checks)))
    rng = Random(32)
    for _ in range(150):
        factors = [{0} | {rng.randrange(16) for _ in range(rng.randrange(4))}
                   for _ in range(rng.randrange(9))]
        check_factors(factors)
    check_factors([{0, 1}, {0, 2}, {0, 4}, {0, 8}])
    print(f"Physical sectors with a root matching and maximum variation ranks: {totals}")
    print("Binary all-target factor compression, sharpness and rank saturation verified")
