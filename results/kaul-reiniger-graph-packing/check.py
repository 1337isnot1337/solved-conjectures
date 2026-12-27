"""Check the two packing classifications on all simple graphs of orders 1 to 7."""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def canonical(adj):
    """Canonical adjacency matrix, permuting within isomorphism-invariant classes."""
    degrees = [a.bit_count() for a in adj]
    groups = defaultdict(list)
    for v, a in enumerate(adj):
        profile = tuple(sorted(degrees[w] for w in vertices(a)))
        groups[degrees[v], profile].append(v)
    orders = [permutations(groups[key]) for key in sorted(groups)]
    best = None
    for parts in product(*orders):
        order = sum(parts, ())
        row = [0] * len(adj)
        for i, v in enumerate(order):
            for j in range(i):
                if adj[v] & (1 << order[j]):
                    row[i] |= 1 << j
                    row[j] |= 1 << i
        if best is None or row < best:
            best = row
    return tuple(best)


def grow(smaller, n):
    """Add one vertex in every possible way to representatives of order n-1."""
    result = set()
    for graph in smaller:
        for mask in range(1 << (n - 1)):
            adj = [*graph, mask]
            for j in vertices(mask):
                adj[j] |= 1 << (n - 1)
            result.add(canonical(adj))
    return result


def model(n, edges):
    adj = [0] * n
    for i, j in edges:
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    return canonical(adj)


class Graph:
    def __init__(self, adj):
        self.adj = adj
        self.n = len(adj)
        self.all = (1 << self.n) - 1
        self.deg = tuple(sorted((a.bit_count() for a in adj), reverse=True))
        self.top = [sum(self.deg[:k]) for k in range(self.n + 1)]
        self.excess = sum(max(d - 2, 0) for d in self.deg)
        self.degeneracy = max(
            min((adj[i] & mask).bit_count() for i in vertices(mask))
            for mask in range(1, self.all + 1)
        )

    def cliques(self, size):
        for subset in combinations(range(self.n), size):
            mask = sum(1 << v for v in subset)
            if all(mask & ~(self.adj[v] | (1 << v)) == 0 for v in subset):
                yield subset

    def across(self, r):
        for subset in combinations(range(self.n), r):
            other = self.all ^ sum(1 << v for v in subset)
            if all(other & ~self.adj[v] == 0 for v in subset):
                return True
        return False

    def common(self, size, count):
        for clique in self.cliques(size):
            neighbors = self.all
            for v in clique:
                neighbors &= self.adj[v]
            if neighbors.bit_count() >= count:
                return True
        return False

    def clique_union(self, size):
        return all(
            a.bit_count() == size - 1 and
            all((a | (1 << i)) == (self.adj[j] | (1 << j)) for j in vertices(a))
            for i, a in enumerate(self.adj)
        )


def packs(g, h):
    """Search all injections of H into the complement of G, pruning only conflicts."""
    order = sorted(range(h.n), key=lambda x: -h.adj[x].bit_count())
    image = [-1] * h.n

    def extend(k, free):
        if not free:
            return True
        u = order[k]
        available = free
        for v in vertices(h.adj[u]):
            if image[v] >= 0:
                available &= ~g.adj[image[v]]
        for p in vertices(available):
            image[u] = p
            if extend(k + 1, free ^ (1 << p)):
                return True
        image[u] = -1
        return False

    return extend(0, g.all)


def degree_exception(g, h, d):
    n, b = g.n, g.deg[0]
    if b == 1 and g.deg[-1] == 1 and 1 <= d <= n // 2 and h.deg[0] == n - d:
        return (d % 2 == 1 and h.across(d)) or h.common(d, n - 2*d + 1)
    if b < 2 or d != 1:
        return False
    if n == 2*b and h.deg == (1,) * n:
        return g.common(b + 1, 0) or (b % 2 == 1 and g.across(b))
    return (n >= 2*(b + 1) and g.clique_union(b + 1) and
            h.deg == (n - 2*b + 1,) + (1,) * (n - 1))


def main():
    graphs = {()}
    counts = Counter()
    for n, wanted in enumerate((1, 2, 4, 11, 34, 156, 1044), 1):
        graphs = grow(graphs, n)
        if len(graphs) != wanted:
            raise ValueError((n, len(graphs), wanted))
        rep = [Graph(a) for a in sorted(graphs)]
        leaves = set()
        if n >= 6 and n % 3 == 0:
            edges = [(0, i) for i in range(1, n - 2)] + [(n - 2, n - 1)]
            leaves = {model(n, edges), model(n, edges + [(1, n - 1)])}
        for g, h in product(rep, repeat=2):
            b, d0 = g.deg[0], h.degeneracy
            test_leaf = (h.degeneracy <= 1 and (n % 2 or b >= 2)
                         and 3*b + h.excess == n + 1)
            if not test_leaf and h.top[b] + g.top[d0] > n:
                continue
            failed = not packs(g, h)
            if test_leaf:
                counts["leaf pairs"] += 1
                counts["leaf failures"] += failed
                if failed != (g.clique_union(3) and h.adj in leaves):
                    raise ValueError(("leaf", g.adj, h.adj, failed))
            # Beyond n the top sum is constant and no new exception is possible.
            for d in range(d0, n + 1):
                if h.top[b] + g.top[d] > n:
                    break
                counts["degree triples"] += 1
                counts["degree failures"] += failed
                if failed != degree_exception(g, h, d):
                    raise ValueError(("degree", g.adj, h.adj, d, failed))
        print(n, len(rep), "graphs")
    print(dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
