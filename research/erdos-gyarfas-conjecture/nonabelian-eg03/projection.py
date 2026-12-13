"""Small independent checks of the projections in PROJECTION.md. Python 3.12."""

from collections import Counter, deque


def mul(g, h):
    x, y = g
    u, v = h
    return x * u % 7, (x * v + y) % 7


identity = (1, 0)
ports = {"a": (2, 0), "A": (4, 0), "b": (6, 1)}
inverse = {"a": "A", "A": "a", "b": "b"}


def affine_cycles(matching=None, simple_image=False, cap=8):
    """Oriented cycles in the double cover from L_1, M-edge first if fixed."""
    result = Counter()

    def visit(g, side, used, word):
        for s in ports:
            if matching and (s == matching) != (side == 0):
                continue
            h = mul(g, ports[inverse[s] if side else s])
            t = 1 - side
            length = len(word) + 1
            if (h, t) == (identity, 0):
                if length > 2:
                    result[length] += 1
                continue
            if length >= cap or (h, t) in used or (simple_image and (h, side) in used):
                continue
            visit(h, t, used | {(h, t)}, word + s)

    visit(identity, 0, {(identity, 0)}, "")
    return result


def check_affine():
    group = {(u, v) for u in range(1, 7) for v in range(7)}
    reached = {identity}
    q = deque(reached)
    while q:
        g = q.popleft()
        for s in ports.values():
            h = mul(g, s)
            if h not in reached:
                q.append(h)
                reached.add(h)
    assert reached == group
    assert all(mul(ports[k], ports[inverse[k]]) == identity for k in ports)
    upstairs = affine_cycles()
    downstairs = affine_cycles(simple_image=True)
    assert not upstairs[4] and upstairs[8] and not downstairs[8]
    for label in ("a", "A"):
        assert affine_cycles(label)[8]
        assert affine_cycles(label, True, 42) == {12: 1}
    assert affine_cycles("b", True, 16)[16]
    print("Affine example from L_1:", dict(sorted(upstairs.items())),
          "with simple image:", dict(sorted(downstairs.items())))


def homology_lift(neighbors):
    """Edges are identified by their ends and their color, even in the dipole."""
    seen = {0}
    q = deque(seen)
    voltage = {}
    rank = 0
    while q:
        u = q.popleft()
        for c, v in enumerate(neighbors[u]):
            if (u, c) in voltage:
                continue
            if v in seen:
                bit = 1 << rank
                rank += 1
            else:
                bit = 0
                seen.add(v)
                q.append(v)
            voltage[u, c] = voltage[v, c] = bit
    n = len(neighbors)
    assert len(seen) == n
    return [[v + n * (s ^ voltage[u, c]) for c, v in enumerate(row)]
            for s in range(1 << rank) for u, row in enumerate(neighbors)]


def check_tower():
    adj = [[1] * 3, [0] * 3]
    for i in range(3):
        g = 2 << i
        colors = [0, 1] * (g // 2)
        u = 0
        base, expanded = [], []
        for c in colors:
            base.append(u)
            expanded.extend([(u, 1 - c), (u, c)])
            u = adj[u][c]
        assert u == 0 and len(set(base)) == g and len(set(expanded)) == 2 * g
        # Check the girth at every root by deleting each edge and finding
        # the shortest path between its ends. Keep parallel colors distinct.
        minimum = len(adj) + 1
        for root, row in enumerate(adj):
            for color, target in enumerate(row):
                if root >= target:
                    continue
                dist = {root: 0}
                q = deque(dist)
                while q:
                    x = q.popleft()
                    for s, y in enumerate(adj[x]):
                        if y in dist or (x == root and s == color):
                            continue
                        dist[y] = dist[x] + 1
                        q.append(y)
                minimum = min(minimum, dist.get(target, len(adj)) + 1)
        assert minimum == g
        print("Base order, girth, expanded witness:", len(adj), g, 2 * g)
        if i < 2:
            adj = homology_lift(adj)


def check_doubled_cycles():
    # Coordinates are slots modulo 2m. Opposite slots project to the same dart.
    for j in range(2, 11):
        for m, steps in [(2**j - 1, 1)] + ([(2**j - 4, 4)] if j >= 4 else []):
            connector = ([(0, 0), (1, 0)] if steps == 1 else
                         [(0, 0), (1, 0), (1, 1), (1, 2), (2, 0)])
            shifted = [(u, v + m) for u, v in connector]
            cycle = (connector + [(connector[-1][0], v) for v in range(1, m)]
                     + shifted[::-1] + [(0, v) for v in range(m + 1, 2 * m)])
            assert len(cycle) == len(set(cycle)) == 2**(j + 1) == 2 * (m + steps)
            crossings = {frozenset((a, b)) for path in (connector, shifted)
                         for a, b in zip(path, path[1:]) if a[0] != b[0]}
            for a, b in zip(cycle, cycle[1:] + cycle[:1]):
                if a[0] == b[0]:
                    assert (a[1] - b[1]) % (2 * m) in {1, 2 * m - 1}
                else:
                    assert frozenset((a, b)) in crossings
            assert len({(u, v % m) for u, v in cycle}) < len(cycle)
    print("Doubled polygons: 9 odd and 7 even parameter checks")


if __name__ == "__main__":
    check_affine()
    check_tower()
    check_doubled_cycles()
