"""Compare the matching formula to direct F5 circulation counts, cut by cut."""

from collections import Counter, deque
from itertools import combinations, product


def rooted_forest(adjacency, seeds):
    parent = {v: (None, None) for v in seeds}
    order = list(parent)
    for v in order:
        for w, edge in adjacency[v]:
            if w not in parent:
                parent[w] = v, edge
                order.append(w)
    return parent, order


def xor_basis(vectors):
    basis = {}
    for v in vectors:
        while v:
            bit = v.bit_length()
            if bit not in basis:
                basis[bit] = v
                break
            v ^= basis[bit]
    return basis


def reduce_vector(v, basis):
    for bit in sorted(basis, reverse=True):
        if v & (1 << (bit - 1)):
            v ^= basis[bit]
    return v


def graph_data(edges):
    n = max(max(edge) for edge in edges) + 1
    adj = [[] for _ in range(n)]
    for e, (v, w) in enumerate(edges):
        adj[v].append((w, e))
        adj[w].append((v, e))
    parent, order = rooted_forest(adj, [0])
    assert len(order) == n and all(len(a) == 3 for a in adj)
    tree = {e for _, e in parent.values() if e is not None}
    chords = [e for e in range(len(edges)) if e not in tree]
    signatures = [0] * len(edges)
    for bit, e in enumerate(chords):
        signatures[e] = 1 << bit
        for v in edges[e]:
            while parent[v][0] is not None:
                v, f = parent[v]
                signatures[f] ^= 1 << bit
    return adj, parent, order, chords, signatures


def direct_counts(edges, data):
    adj, parent, order, chords, _ = data
    counts = Counter()
    for values in product(range(1, 5), repeat=len(chords)):
        current = [0] * len(edges)
        divergence = [0] * len(adj)
        for e, value in zip(chords, values):
            u, v = edges[e]
            current[e] = value
            divergence[u] += value
            divergence[v] -= value
        for v in reversed(order[1:]):
            u, e = parent[v]
            current[e] = (divergence[v] if edges[e][1] == v else -divergence[v]) % 5
            if not current[e]:
                break
            divergence[u] += divergence[v]
        else:
            cut = 0
            for v, neighbors in enumerate(adj):
                outward = [(current[e] if edges[e][0] == v else -current[e]) % 5
                           for _, e in neighbors]
                assert sum(outward) % 5 == 0
                repeated = next(a for a in outward if outward.count(a) == 2)
                if repeated in (2, 3):
                    cut |= 1 << v
            counts[cut] += 1
    return counts


def matching_count(edges, data, cut):
    adj, parent, order, chords, signature = data
    cross = [[] for _ in adj]
    increments = [2] * len(edges)
    same = []
    for e, (v, w) in enumerate(edges):
        if ((cut >> v) ^ (cut >> w)) & 1:
            cross[v].append((w, e))
            cross[w].append((v, e))
        else:
            same.append(e)

    seen = set()
    owner = {}
    path = {}
    cycle_signatures = []
    trees = 0

    def direct(e, u):
        increments[e] = 1 if edges[e][0] == u else -1

    for ref in range(len(adj)):
        if ref in seen:
            continue
        _, component = rooted_forest(cross, [ref])
        seen.update(component)
        excess = sum(len(cross[v]) for v in component) // 2 - len(component)
        if excess > 0:
            return 0
        if excess < 0:
            roots = [ref]
            for v in component:
                owner[v] = trees
            trees += 1
        else:
            degrees = {v: len(cross[v]) for v in component}
            queue = deque(v for v in component if degrees[v] == 1)
            while queue:
                v = queue.popleft()
                degrees[v] = 0
                for w, _ in cross[v]:
                    if degrees[w]:
                        degrees[w] -= 1
                        if degrees[w] == 1:
                            queue.append(w)
            roots = [v for v in component if degrees[v]]
            if len(roots) % 4:
                return 0
            used = set()
            v = roots[0]
            for _ in roots:
                w, e = next((w, e) for w, e in cross[v] if degrees[w] and e not in used)
                used.add(e)
                direct(e, v)
                v = w
            assert v == roots[0]
            cycle_signature = 0
            for e in used:
                cycle_signature ^= signature[e]
            cycle_signatures.append(cycle_signature)
        par, traversal = rooted_forest(cross, roots)
        for v in traversal:
            u, e = par[v]
            path[v] = 0 if u is None else path[u] ^ signature[e]
            if u is not None:
                direct(e, v)

    phase = [0] * len(adj)
    for v in order[1:]:
        u, e = parent[v]
        phase[v] = phase[u] + (increments[e] if edges[e][0] == u else -increments[e])
    target = 0
    for bit, e in enumerate(chords):
        u, v = edges[e]
        error = (phase[u] + increments[e] - phase[v]) % 4
        assert error in (0, 2)
        target |= (error // 2) << bit
    basis = xor_basis(cycle_signatures)
    pairs = [[] for _ in range(trees)]
    for e in same:
        v, w = edges[e]
        if v in owner and w in owner and owner[v] != owner[w]:
            i, j = sorted((owner[v], owner[w]))
            pairs[i].append((j, reduce_vector(path[v] ^ path[w], basis)))

    def count(remaining, parity):
        if not remaining:
            return int(parity == 0)
        i = min(remaining)
        return sum(count(remaining - {i, j}, parity ^ label)
                   for j, label in pairs[i] if j in remaining)

    return count(set(range(trees)), reduce_vector(target, basis)) << (
        1 + len(cycle_signatures) - len(basis))


def main():
    graphs = {
        "triple edge": [(0, 1)] * 3,
        "K4": list(combinations(range(4), 2)),
        "cube": [(v, v ^ (1 << b)) for v in range(8) for b in range(3)
                 if v < v ^ (1 << b)],
        "Petersen": [(v, (v + 1) % 5) for v in range(5)]
                    + [(5 + v, 5 + (v + 2) % 5) for v in range(5)]
                    + [(v, 5 + v) for v in range(5)],
    }
    for name, edges in graphs.items():
        data = graph_data(edges)
        direct = direct_counts(edges, data)
        for cut in range(1 << len(data[0])):
            assert matching_count(edges, data, cut) == direct[cut], (name, cut)
        print(f"{name}: {sum(direct.values())} flows on {len(direct)} ordered cuts")


if __name__ == "__main__":
    main()
