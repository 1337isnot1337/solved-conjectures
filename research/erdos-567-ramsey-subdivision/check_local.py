"""Test the local counts for the one-edge subdivision, using only the standard library."""

from itertools import combinations, product

from check_pages import forbidden


def common(adj, x, y):
    return adj[x] & adj[y]


def has_copy(adj):
    for x, y in combinations(range(len(adj)), 2):
        p = common(adj, x, y)
        if len(p) >= 3 and any(p & adj[z] for z in p):
            return True
    return False


def unmatched(adj, x, y):
    a = adj[x] - adj[y] - {y}
    b = adj[y] - adj[x] - {x}
    return {z for z in a if not (adj[z] & b)}


def check_local(adj):
    books = 0
    for x, row in enumerate(adj):
        for v in row:
            p = common(adj, x, v)
            if len(p) < 3:
                continue
            books += 1
            seen = set()
            for y in p:
                assert p - {y} <= unmatched(adj, x, y)
                extra = common(adj, x, y) - {v}
                assert not (extra & seen)
                seen.update(extra)
            assert seen <= unmatched(adj, x, v)
    return books


def check_small(n):
    pairs = list(combinations(range(n), 2))
    index = {e: 1 << j for j, e in enumerate(pairs)}
    index.update({(y, x): v for (x, y), v in list(index.items())})
    copies = forbidden(n, 3, index)
    free = books = shifts = 0
    for mask in range(1 << len(pairs)):
        adj = [set() for _ in range(n)]
        for x, y in pairs:
            if mask & index[x, y]:
                adj[x].add(y)
                adj[y].add(x)
        assert has_copy(adj) == any(mask & f == f for f in copies)
        if has_copy(adj):
            continue
        free += 1
        books += check_local(adj)
        # A shift is an injective choice of an adjacent image at each vertex.
        if any(not s for s in adj):
            continue
        for perm in product(*adj):
            if len(set(perm)) < n:
                continue
            if any(perm[y] not in adj[perm[x]] for x, y in pairs if y in adj[x]):
                continue
            shifts += 1
            for v, x in enumerate(perm):
                for w in common(adj, v, x):
                    assert len(common(adj, v, w)) <= 2
    return free, books, shifts


def lift(q, b, sums):
    adj = [set() for _ in range(b * q)]
    for (i, j), a in zip(combinations(range(b), 2), sums):
        for s in range(q):
            x, y = i*q + s, j*q + (a-s) % q
            adj[x].add(y)
            adj[y].add(x)
    return adj


def check_lifts():
    # Switching labels by a constant per fibre normalizes the first row to zero.
    free = 0
    for suffix in product(range(3), repeat=6):
        adj = lift(3, 5, (0,)*4 + suffix)
        if not has_copy(adj):
            free += 1
            assert all(len(common(adj, i, j)) <= 2 for i, j in combinations(range(15), 2))
    even = lift(2, 5, (1,)*10)
    assert not has_copy(even) and len(common(even, 0, 2)) == 3
    return free


def check_cone():
    # Put an apex over the incidence graph of the projective plane of order 5.
    pts = [(1, i, j) for i, j in product(range(5), repeat=2)]
    pts += [(0, 1, i) for i in range(5)] + [(0, 0, 1)]
    n = len(pts)
    adj = [{2*n} for _ in range(2*n)] + [set(range(2*n))]
    for i, p in enumerate(pts):
        for j, l in enumerate(pts, n):
            if sum(a*b for a, b in zip(p, l)) % 5 == 0:
                adj[i].add(j)
                adj[j].add(i)
    assert not has_copy(adj)
    assert all(len(s) == 7 for s in adj[:-1])
    assert max(len(unmatched(adj, x, y)) - len(common(adj, x, y)) - 2
               for x, row in enumerate(adj) for y in row if len(row) <= len(adj[y])) == 2
    return check_local(adj)


if __name__ == "__main__":
    for order in range(1, 7):
        print(order, check_small(order))
    print("odd lifts free", check_lifts())
    print("cone oriented books", check_cone())
