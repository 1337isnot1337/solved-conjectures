"""Independent finite checks for EXTERNAL-CLAIMS-EG20.md. Python 3.10+, stdlib."""

from itertools import combinations
from math import prod


def spectra(vertices, edges, ports):
    """Enumerate simple cycle lengths and all simple terminal-path lengths."""
    adj = {v: set() for v in vertices}
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
    cycles = set()
    paths = {a + b: set() for a, b in combinations(ports, 2)}

    def walk(root, v, visited):
        if len(visited) >= 3 and root in adj[v]:
            cycles.add(len(visited))
        if root + v in paths:
            paths[root + v].add(len(visited) - 1)
        for u in adj[v] - visited:
            walk(root, u, visited | {u})

    for v in vertices:
        walk(v, v, {v})
    return cycles, paths


def check_exception():
    """Check the three arms and exit paths of X15, independently of the catalogue."""
    code = "N?AA@AODAOP_KGGoGH?"
    vertices = "ABCDEFGHIJKLMNO"
    assert ord(code[0]) - 63 == len(vertices)
    bits = ((ord(c)-63) >> j & 1 for c in code[1:] for j in range(5, -1, -1))
    edges = [(u, v) for i, v in enumerate(vertices) for u in vertices[:i] if next(bits)]
    ports = "EGJ"
    for v in vertices:
        assert sum(v in e for e in edges) == (2 if v in ports else 3)
    _, paths = spectra(vertices, edges, ports)
    assert all(set(range(5, 15)) <= lengths for lengths in paths.values())
    for root, arm in zip(ports, [[4, 10, 1, 6, 13, 2, 12, 8, 0, 5, 9],
                                [6, 1, 10, 4, 11, 5, 9, 3, 12, 2, 7],
                                [9, 3, 8, 0, 11, 4, 10, 1, 6, 13, 2]]):
        assert len(set(arm)) == 11 and vertices[arm[0]] == root
        for i, j in combinations(range(11), 2):
            a, b = sorted((vertices[arm[i]], vertices[arm[j]]))
            assert ((a, b) in edges) == (j == i + 1)


def planted_base():
    """Build the k=4 base, preserving its cycle and its planted chord."""
    m, g = 4096, 11
    adj = [{(i - 1) % m, (i + 1) % m} for i in range(m)]
    free = set(range(m))
    mate = {}

    def match(x, y):
        assert x in free and y in free and x != y and y not in adj[x]
        free.remove(x)
        free.remove(y)
        mate[x] = y
        mate[y] = x
        adj[x].add(y)
        adj[y].add(x)

    def ball(x, radius, unique=False):
        seen = {x}
        front = [(x, None)]
        for _ in range(radius):
            nxt = []
            for v, parent in front:
                for w in adj[v]:
                    if w == parent:
                        continue
                    if w in seen:
                        assert not unique, "cycle of length at most twice the radius"
                        continue
                    seen.add(w)
                    nxt.append((w, v))
            front = nxt
        return seen

    match(0, g - 1)
    switches = 0
    while free:
        x = min(free)
        near = ball(x, g - 2)
        far = free - near
        if far:
            match(x, min(far))
            continue
        y = min(free - {x})
        near |= ball(y, g - 2)
        u = next(i for i in range(m) if i not in near and mate[i] not in near
                 and i not in (0, g - 1))
        v = mate[u]
        adj[u].remove(v)
        adj[v].remove(u)
        free.update((u, v))
        match(x, u)
        match(y, v)
        switches += 1

    assert g - 1 in adj[0]
    for i, nbrs in enumerate(adj):
        assert len(nbrs) == 3 and i not in nbrs and (i + 1) % m in nbrs
        assert all(i in adj[v] for v in nbrs)
        ball(i, 5, unique=True)
    assert 131 < 7*m <= 32771 and 3*g > 32 and 4*g <= 64 <= 7*g
    print(f"Base order {m}, girth {g}, switches {switches}, expanded order {7*m}")


def barrier_counts(end_limit, middle_limit):
    labels = [tuple(i for i in range(13) if mask >> i & 1)
              for mask in range(1, 1 << 13)
              if not (mask & (mask << 2) or mask & (mask << 6))]
    assert len(labels) == 399
    ends = [x for x in labels if len(x) <= end_limit]
    middles = [x for x in ends if len(x) <= middle_limit]

    def compatible(s, x, y):
        return all(s + 2 + abs(i-j) not in {4, 8, 16, 32} for i in x for j in y)

    # Each bit set indexes an allowed right-hand label.
    masks = {s: {x: sum(1 << i for i, y in enumerate(ends) if compatible(s, x, y))
                 for x in ends} for s in range(1, 15)}
    rows = {}
    for a in range(1, 14):
        for b in range(1, 15-a):
            w = f = 0
            for middle in middles:
                xs, ys = masks[a][middle], masks[b][middle]
                w += xs.bit_count() * ys.bit_count()
                while xs:
                    bit = xs & -xs
                    x = ends[bit.bit_length()-1]
                    f += (masks[a+b][x] & ys).bit_count()
                    xs ^= bit
            rows[a, b] = w, f
    assert len(rows) == 91
    w_all = prod(w for w, f in rows.values())
    f_all = prod(f for w, f in rows.values())
    floor = (w_all // f_all).bit_length() - 1
    assert f_all << floor < w_all < f_all << (floor+1)
    print(f"Limits {end_limit},{middle_limit} row (1,1) {rows[1,1]}, floor {floor}")
    return rows, floor


if __name__ == "__main__":
    assert __debug__, "Run without -O"
    h7 = spectra("uvwabcd", "va ab bw cv wd ac cu ud db".split(), "uvw")
    assert h7 == ({3, 5, 6, 7}, {"uv": set(range(2, 7)), "uw": set(range(2, 7)),
                                "vw": set(range(3, 7))})
    diamond = spectra("uvab", "ua ub va vb ab".split(), "uv")
    assert diamond == ({3, 4}, {"uv": {2, 3}})
    assert 1024 < 27 * (7*2 + 8*3) <= 27 * (7*6 + 8*4) < 2048
    check_exception()
    planted_base()
    full, floor = barrier_counts(13, 13)
    assert full[1, 1] == (543958, 111286) and floor == 118
    assert min(f for w, f in full.values()) == 111286 > 1 + 13 * 91**2
    cubic, floor = barrier_counts(2, 1)
    assert cubic[1, 1] == (24680, 11612) and floor == 53
