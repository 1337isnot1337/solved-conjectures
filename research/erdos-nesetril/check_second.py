"""Bounded checks for the examples and deficit arithmetic. Pure Python 3."""

from itertools import combinations, product


def examples(d):
    r, parity = divmod(d, 2)
    target = d * d + r * r - r - 1 + 2 * parity
    parts = [[(i, j) for j in range(r + (parity if i in (4, 0) else 0))]
             for i in range(5)]
    adj = {v: set() for part in parts for v in part}

    def add(u, v):
        adj[u].add(v)
        adj[v].add(u)

    w, y, z = (part[0] for part in parts[:3])
    for i in range(5):
        for u, v in product(parts[i], parts[(i + 1) % 5]):
            if (u, v) != (w, y):
                add(u, v)
    if parity:
        add(w, z)
        assert adj[w] & adj[z]  # a triangle in a graph with exactly K edges

    edges = [(u, v) for u in adj for v in adj[u] if u < v]
    assert len(edges) == d * d + r * r - 1 + parity
    assert max(map(len, adj.values())) == d
    singles = {(y, v) for v in parts[2] if not parity or v != z}
    clique = set(edges) - singles
    assert len(clique) == target

    def conflict(first, second):
        a, b = first
        x, y = second
        return (a in second or b in second or x in adj[a] or x in adj[b]
                or y in adj[a] or y in adj[b])

    assert all(conflict(e, f) for e, f in combinations(clique, 2))
    reuse = [(w, v) for v in parts[4]]
    assert len(reuse) >= len(singles) and set(reuse) <= clique
    assert all(not conflict(e, f) for e, f in zip(sorted(singles), reuse))


def deficits(d):
    r, parity = divmod(d, 2)
    K = d*d + r*r
    cases = 0
    for a in product(range(6), repeat=5):
        A = sum(a)
        if A > 5 or A % 2 != parity:
            continue
        cases += 1
        n = [(d-A)//2 + a[i-2] + a[(i+2) % 5] for i in range(5)]
        assert all(n[i-1]+n[(i+1) % 5] == d-a[i] for i in range(5))
        M = sum(n[i-1]*n[i] for i in range(5))
        if A == parity:
            assert M == K
        if A == 3:
            for j in range(5):
                if a[j] == 1 and a[j-2] + a[(j+2) % 5] == 2:
                    assert n[j] == r + 1
                    assert M == K-d
                    assert M + n[j]+1 == K-r+1
        if A == 5 and min(a) == 0:
            covers = [mask for mask in product((0, 1), repeat=5)
                      if all(mask[i] <= a[i] and mask[i] + mask[i-1] >= 1
                             for i in range(5))]
            if covers:
                assert any(a[i] == 1 and all(mask[i] for mask in covers)
                           for i in range(5))
    return cases


if __name__ == "__main__":
    for degree in range(6, 37):
        examples(degree)
    print("31 sharp examples, including clique and optimal coloring, d=6..36")
    print(sum(deficits(d) for d in range(12, 43)),
          "deficit cases of total at most 5, d=12..42")


def split_pattern(r, m):
    """Independent check for the second odd family and its dense path count."""
    d = 2*r+1
    parts = [[(i, j) for j in range(r + (i < 2))] for i in range(5)]
    w = parts[0][0]
    extra = (5, 0)
    moved = set(parts[1][:m])
    edges = {(a, b) for i in range(5) for a in parts[i]
             for b in parts[(i+1) % 5] if a != w or b not in moved}
    extra_edges = {(extra, y) for y in [w, *moved, *parts[3]]}
    adj = {v: set() for part in parts for v in part}
    adj[extra] = set()
    for a, b in edges | extra_edges:
        adj[a].add(b)
        adj[b].add(a)
    assert len(adj[w]) == d+1-m and len(adj[extra]) == r+m+1
    assert all(len(adj[v]) == d for v in adj if v not in (w, extra))
    assert len(edges | extra_edges) - min(map(len, adj.values())) < d*d+r*r
    clique = (edges - {(z, w) for z in parts[4]}) | {(extra, y) for y in [w, *moved]}
    assert len(clique) == d*d + r*r-r+1
    for (a, b), (c, e) in combinations(clique, 2):
        assert c in adj[a] or c in adj[b] or e in adj[a] or e in adj[b]
    for a, b in edges | extra_edges:
        assert not adj[a] & adj[b]
        assert sum(len(adj[z] & adj[b])-1 for z in adj[a] - {b}) >= (r-2)**2


if __name__ == "__main__":
    count = 0
    for r in range(3, 14):
        for m in range(1, r+1):
            split_pattern(r, m)
            count += 1
    print(count, "split patterns with r=3..13, including clique and path tests")
