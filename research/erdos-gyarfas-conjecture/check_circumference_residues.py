"""Trace physical changes on two and three bins of a path or cycle."""

from itertools import combinations, product


def check_trace(directions, size, operations):
    """Retain margins on every rail. Each passage has its own internal vertex."""
    n = len(directions) * size

    def site(bin_index, x):
        return bin_index * size + (x if directions[bin_index] == 1 else size - 1 - x)

    deleted = set()
    links = []
    saving = 0
    for op in operations:
        ends = [[] for _ in directions]
        for a, b, (x, y) in op:
            v, w = site(a, x), site(b, y)
            ends[a].append(v)
            ends[b].append(w)
            links.append((v, w))
        for left, right in map(sorted, ends):
            assert left < right and deleted.isdisjoint(range(left, right))
            deleted.update(range(left, right))
        saving += sum(abs(i - j) for i, j in ends) - 2 * len(op)

    adj = [[] for _ in range(n + len(links))]

    def join(v, w):
        adj[v].append(w)
        adj[w].append(v)

    for i in range(n - 1):
        if i not in deleted:
            join(i, i + 1)
    for i, (v, w) in enumerate(links, n):
        join(v, i)
        join(i, w)
    for closing in (0, 1):
        if closing:
            join(n - 1, 0)
        active = {v for v, nbrs in enumerate(adj) if nbrs}
        assert all(len(adj[v]) == (1 + closing if v in (0, n - 1) else 2)
                   for v in active)
        prev, v = -1, 0
        while True:
            active.remove(v)
            nxt = [w for w in adj[v] if w != prev]
            if not nxt:
                assert not closing and v == n - 1
                break
            prev, v = v, nxt[0]
            if v == 0:
                assert closing and prev == n - 1
                break
        assert not active
        assert sum(map(len, adj)) == 2 * (n - 1 + closing - saving)


def two_bins():
    # Cross both passages within each selected interval of length two.
    count = 0
    for sign in (-1, 1):
        for mask in product((0, 1), repeat=8):
            if sum(mask) % 2:
                continue
            ops = []
            for i, selected in enumerate(mask):
                if selected:
                    a = 1 + 4 * i
                    ops.append(((0, 1, (a, a + 2)), (0, 1, (a + 2, a))))
            check_trace((1, sign), 34, ops)
            count += 2
    return count


def three_bins():
    count = 0
    choices = [None, *combinations(range(5), 3)]
    for b, c in product((-1, 1), repeat=2):
        u, v, w = (0, 1, 2) if b == c else (1, 0, 2)
        for selected in product(choices, repeat=3):
            ops = []
            for i, triple in enumerate(selected):
                if triple:
                    x, y, z = (1 + 5 * i + j for j in triple)
                    ops.append(((u, v, (x, x)), (w, u, (y, y)), (v, w, (z, z))))
            check_trace((1, b, c), 17, ops)
            count += 2
    return count


if __name__ == "__main__":
    print("two-bin paths and cycles", two_bins())
    print("three-bin paths and cycles", three_bins())
