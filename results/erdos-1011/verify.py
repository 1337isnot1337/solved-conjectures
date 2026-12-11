"""Small exhaustive checks for the written bounds. Python 3, standard library."""

from itertools import product


def indices(mask):
    while mask:
        low = mask & -mask
        mask -= low
        yield low.bit_length() - 1


def triangle_free(n):
    """All labelled triangle-free graphs, by the last vertex's independent set."""
    if not n:
        yield (), [0]
        return
    bit = 1 << (n - 1)
    for adj, sets in triangle_free(n - 1):
        for mask in sets:
            new = tuple(a | (bit if mask >> i & 1 else 0)
                        for i, a in enumerate(adj)) + (mask,)
            yield new, sets + [x | bit for x in sets if not x & mask]


def T(n):
    return n * n // 4


def small_orders():
    counts = []
    for n in range(7):
        count = 0
        for adj, sets in triangle_free(n):
            count += 1
            edges = sum(map(int.bit_count, adj)) // 2
            # The union of two independent sets induces a bipartite graph.
            bipartite = {x | y for x in sets for y in sets}
            largest = max(map(int.bit_count, bipartite))
            s = n - largest
            assert 4 * edges <= n * largest
            for kept in bipartite:
                if kept.bit_count() == largest:
                    alpha = max(x.bit_count() for x in sets if not x & kept)
                    assert edges <= T(largest) + s*s - (s-alpha)**2
            for k in range(min(s, n // 5) + 1):
                assert edges <= T(n-k) + k*k
        counts.append(count)
    assert counts == [1, 1, 2, 7, 41, 388, 5789]
    print("Labelled triangle-free graphs by order 0–6:", counts)


def pentagons():
    for k in range(1, 21):
        for n in range(5*k, 5*k+50):
            a = (n-3*k) // 2
            sizes = [k, k, k, a, n-3*k-a]
            assert min(sizes) == k
            assert sum(x*y for x, y in zip(sizes, sizes[1:] + sizes[:1])) == T(n-k) + k*k
    # Every cyclic size vector, including unequal noncanonical extremizers.
    for sizes in product(range(1, 10), repeat=5):
        n, k = sum(sizes), min(sizes)
        edges = sum(x*y for x, y in zip(sizes, sizes[1:] + sizes[:1]))
        described = False
        for i in range(5):
            s, p, u, v, q = sizes[i:] + sizes[:i]
            if s == min(p, q) == k and abs((p+v) - (q+u)) <= 1:
                described = True
        assert edges <= T(n-k) + k*k
        assert (edges == T(n-k) + k*k) == described
    for m in range(40):
        for u, v in product(range(m+1), repeat=2):
            if u + v <= m:
                a = min(m-v, max(u, m // 2))
                assert a*(m-a) == max(i*(m-i) for i in range(u, m-v+1))
    print("Pentagon edge counts and constrained balancing passed")


def mycielski(n, edges):
    doubled = edges | {(u, v+n) for u, v in edges} | {(v, u+n) for u, v in edges}
    return 2*n+1, doubled | {(i+n, 2*n) for i in range(n)}


def six_colors():
    n, edges = mycielski(5, {(i, (i+1) % 5) for i in range(5)})
    assert (n, len(edges)) == (11, 20)
    palette = [0, 1, 0, 1, 2]*2 + [3]
    assert all(palette[u] != palette[v] for u, v in edges)
    # Check the extension rule on every possible neighborhood on the left.
    types = []
    for mask in range(1 << n):
        if any((mask >> u) & (mask >> v) & 1 for u, v in edges):
            continue
        seen = {palette[i] for i in indices(mask)}
        if 3 in seen:
            assert set(range(3)) - seen
        types.append(mask)
    assert len(types) == 103
    n, edges = mycielski(*mycielski(n, edges))
    assert (n, len(edges)) == (47, 236)
    left = set(range(11, 22)) | {46}
    right = set(range(23, 46))
    assert all(not ({u, v} <= left or {u, v} <= right) for u, v in edges)
    assert len(edges) - len(left)*len(right) == -40
    print("Checked 103 Grötzsch types and the order-47 construction")


if __name__ == "__main__":
    small_orders()
    pentagons()
    six_colors()
