"""Finite check of simultaneous extensions at two separated induced paths."""
from itertools import combinations, product


def check(ok, *why):
    if not ok:
        raise ValueError(why)


def ordered_block(path, adj):
    a, b, c = path
    first = adj[a] & adj[c]
    second = adj[a] - adj[c]
    third = adj[c] - adj[a]
    fourth = adj[b] - set(path) - first - second - third

    def by_middle(vertices):
        return sorted(vertices, key=lambda v: (v not in adj[b], v))

    return [a] + by_middle(first) + by_middle(second) + [c] + by_middle(third) + by_middle(fourth)


def extend(order, path):
    a, b, c = path
    if a not in order:
        return order + [a]
    if c not in order:
        return [v for v in order if v != a] + [a, c]
    return order + [b]


def transitive(order, adj):
    return all(c in adj[a] or b not in adj[a] or c not in adj[b]
               for a, b, c in combinations(order, 3))


def test(rest, choices, extra):
    p, q = (0, 1, 2), (3, 4, 5)
    adj = [set() for _ in range(len(rest)+6)]

    def edge(x, y):
        adj[x].add(y)
        adj[y].add(x)

    for a, b, c in (p, q):
        edge(a, b)
        edge(b, c)
    for v, code in zip(rest, choices):
        # Each other vertex can see any subset of at most one triple.
        side = p if code < 8 else q
        mask = code if code < 8 else code-7
        for i, a in enumerate(side):
            if mask >> i & 1:
                edge(a, v)
    for e in extra:
        edge(*e)
    left = ordered_block(p, adj)
    right = ordered_block(q, adj)
    middle = [v for v in rest if v not in left and v not in right]
    order = left + middle + right[::-1]
    check(sorted(order) == list(range(len(adj))), order, adj)
    count = 0
    for size in range(len(adj)+1):
        for selected in combinations(order, size):
            if not transitive(selected, adj):
                continue
            lifted = extend(list(selected), p)
            lifted = extend(lifted[::-1], q)[::-1]
            check(len(set(lifted)) == size+2 and set(selected) <= set(lifted)
                  and transitive(lifted, adj), order, adj, selected, lifted)
            count += 1
    return count


if __name__ == "__main__":
    graphs = sets = 0
    for k in range(3):
        rest = range(6, 6+k)
        for choices in product(range(15), repeat=k):
            for bits in range(1 << (k*(k-1)//2)):
                extra = [e for i, e in enumerate(combinations(rest, 2)) if bits >> i & 1]
                sets += test(rest, choices, extra)
                graphs += 1
    check((graphs, sets) == (466, 77089), graphs, sets)
    print("Graphs, ordered transitive subsets", graphs, sets)
