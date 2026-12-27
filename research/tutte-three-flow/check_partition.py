"""Finite tests below the conjectured threshold. Python 3.10+, no packages."""
from collections import Counter
from functools import lru_cache
from itertools import combinations


def bits(s):
    while s:
        v = s & -s
        yield v
        s -= v


def nonempty(s):
    x = s
    while x:
        yield x
        x = (x - 1) & s


def unions(parts):
    result = [0]
    for part in parts:
        result += [part | x for x in result]
    return result


def intersection(items):
    result = next(items)
    for x in items:
        result &= x
    return result


def test(n, edges, expected):
    full = (1 << n) - 1
    assert all(u != v for u, v in edges)
    assert all(sum(i in e for e in edges) == 5 for i in range(n))
    pairs = [(1 << u) | (1 << v) for u, v in edges]
    e = [sum(x & p == p for p in pairs) for x in range(full + 1)]
    cut = [5 * x.bit_count() - 2 * e[x] for x in range(full + 1)]
    conn = min(cut[1:-1])
    assert conn == expected

    def cross(a, b):
        assert not a & b
        return e[a | b] - e[a] - e[b]

    def slack(x, p):
        return 4 * x.bit_count() - 3 * (x & p).bit_count() - e[x]

    # Rule out all exact indegree assignments, independently of the construction.
    for choice in combinations(bits(full), n // 2):
        p = sum(choice)
        assert any(slack(x, p) < 0 for x in range(1, full))

    best = -1
    choices = []
    feasible = 0
    for choice in combinations(bits(full), n // 2 - 1):
        p = sum(choice)
        vals = [slack(x, p) for x in range(full + 1)]
        if min(vals) < 0:
            continue
        feasible += 1
        z = 0
        for x, val in enumerate(vals):
            if not val:
                z |= x
        assert vals[z] == 0
        if z.bit_count() > best:
            best = z.bit_count()
            choices = []
        if z.bit_count() == best:
            choices.append((p, z))
    assert choices
    stats = Counter()
    forms = Counter()
    for p, z in choices:
        w = full ^ z
        f = {x: slack(x | z, p) for x in nonempty(w)}
        f[0] = 0
        assert f[w] == 3 and min(f[x] for x in nonempty(w)) >= 1

        @lru_cache(None)
        def exposed(block):
            # Direct test on the original vertices. Vary all signs in this block.
            total = (p & block).bit_count()
            boundary = {v for v in bits(block) if cross(v, w ^ block)}
            for choice in combinations(bits(block), total):
                local = sum(choice) | (p & z)
                val = {x: slack(z | x, local) for x in nonempty(block)}
                assert val[block] == 2
                if min(val.values()) > 0:
                    boundary = {v for v in boundary
                                if any(x & v and val[x] == 1 for x in val)}
                    if not boundary:
                        return True
            return False

        @lru_cache(None)
        def reverse_one(block):
            # Separately try every choice with one extra positive vertex.
            # A returned edge into Z is credited only at its endpoint.
            required = {v for v in bits(block) if cross(v, z)}
            for choice in combinations(bits(block), (p & block).bit_count() + 1):
                local = sum(choice) | (p & z)
                vals = {x: slack(z | x, local) for x in nonempty(block)}
                assert vals[block] == -1
                required = {v for v in required
                            if any(y + bool(x & v) < 0 for x, y in vals.items())}
                if not required:
                    return True
            return not required

        seen = set()

        def search(fixed):
            if fixed in seen:
                return
            seen.add(fixed)
            stats['states'] += 1
            ordinary = list(bits(w ^ sum(fixed)))
            sets = unions(list(fixed) + ordinary)[1:]
            for block in fixed:
                assert f[block] == 2
                assert all(f[x] >= 2 for x in sets if x & block)
                assert exposed(block)
                assert reverse_one(block)
            ready = False
            for q in ordinary:
                t = min(f[x] for x in sets if x & q)
                assert t in (1, 2)
                if t == 1:
                    continue
                ready = True
                core = intersection(x for x in sets if x & q and f[x] == 2)
                assert f[core] == 2
                remain = [a for a in fixed if not a & core]
                if len(remain) < len(fixed):
                    stats['nested steps'] += 1
                search(tuple(sorted(remain + [core])))
            if ready:
                return
            small = [x for x in sets if f[x] == 1]
            ones = [x for x in small if not any(x != y and x & y == x for y in small)]
            parts = list(fixed) + ones
            assert all(not a & b for a, b in combinations(parts, 2))
            assert sum(parts) == w
            assert not any(cross(a, b) for a, b in combinations(ones, 2))
            a, b = len(ones), len(fixed)
            assert sum(cross(x, y) for x, y in combinations(parts, 2)) == a + 2*b - 3
            assert cut[z] >= 6 + (conn - 2)*a + (conn - 4)*b
            forms[a, b, cut[z]] += 1
            stats['terminal states'] += 1

        search(())
    print(n, 'vertices, connectivity', conn, 'feasible', feasible, 'maximal', len(choices),
          'max size', best, dict(stats), 'forms (a,b,cut)', dict(forms), flush=True)


def doubled_triangles():
    # Replace each vertex of K4 by a doubled triangle, assigning one link per corner.
    edges = []
    ports = {}
    for i in range(4):
        block = [3*i + j for j in range(3)]
        edges.extend(list(combinations(block, 2)) * 2)
        for v, j in zip(block, [x for x in range(4) if x != i]):
            ports[i, j] = v
    edges += [(ports[i, j], ports[j, i]) for i, j in combinations(range(4), 2)]
    return edges


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions.')
    bridge = [(0, 3)]
    for v in (0, 3):
        bridge += [(v, v+1)] * 2 + [(v, v+2)] * 2 + [(v+1, v+2)] * 3
    test(6, bridge, 1)
    test(12, doubled_triangles(), 3)
