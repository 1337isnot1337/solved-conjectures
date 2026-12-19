"""Crossed pairs and sum/difference classes. Python 3.10+, assertions on."""
from collections import Counter, defaultdict
from itertools import combinations, product


def check(edges, q, f, g, mod):
    assert len(set(edges)) == len(edges)
    for i, j in combinations(range(3), 2):
        assert len({(e[i], e[j]) for e in edges}) == len(edges)
    occupied = set(product(range(q), repeat=2))
    part = {(x, y): (f[x]-g[y]) % mod for x, y in occupied}
    blocks = Counter(part.values())
    energy = sum(v*v for v in blocks.values())
    assert energy == sum(part[a] == part[b] for a in occupied for b in occupied)
    classes = defaultdict(list)
    total = len(edges)
    for x, y, z in edges:
        classes[z, (f[x]+g[y]) % mod].append((x, y))
    neighbors = {}
    local = set()
    ordered = 0
    count = Counter()
    dz = Counter(z for x, y, z in edges)
    for x, y, z in edges:
        for u, v, w in edges:
            if z != w:
                continue
            a, b = (x, v), (u, y)
            same = (f[x] + g[y] - f[u] - g[v]) % mod == 0
            assert same == (part[a] == part[b])
            if same:
                ordered += 1
                count[x, y, z] += 1
            if (x, y) == (u, v):
                continue
            assert a != b
            assert (a, z) not in neighbors
            neighbors[a, z] = b
            if same and a < b:
                assert (a, b) not in local
                local.add((a, b))
    assert all(neighbors[b, z] == a for (a, z), b in neighbors.items())
    assert ordered == sum(len(v)**2 for v in classes.values())
    assert ordered == total + 2*len(local)
    assert total**2 <= len(classes)*ordered
    for L in (1, 2, 3, 4):
        popular = [e for e in edges if count[e]*L >= dz[e[2]]]
        assert len(popular)**2 <= L*len(dz)*(len(popular) + 2*len(local))
    return total, len(local)


def boxes():
    # Index identities behind both geometric sums, without floating point.
    n = 0
    for a in range(11):
        for b in range(a, 14):
            for c in range(b, 18):
                t, i, j = a+b+c, b-a, c-b
                assert t-2*i-j == 3*a
                for r in (4, 6, 8, 10, 12):
                    # Raise the nonlinear summand to power 6r.
                    assert 3*r*t+6*a == (3*r+2)*t-4*i-2*j
                    assert (r-1)*3+2 < (r+1)*3
                    n += 1
    return n


def main():
    total = arcs = active = 0
    for q in (2, 3):
        table = [(x, y, (x+y) % q) for x, y in product(range(q), repeat=2)]
        maps = list(product(range(2), repeat=q))
        for mask in range(1, 1 << len(table)):
            edges = [e for i, e in enumerate(table) if mask >> i & 1]
            for f, g in product(maps, repeat=2):
                _, e = check(edges, q, f, g, 2)
                total += 1
                arcs += e
                active += bool(e)
        m, inside = check(table, q, tuple(range(q)), tuple(range(q)), q)
        assert 2*inside == q*q*(q-1) and m == q*q
    # The identities also hold for a nonadditive partial table.
    q = 7
    edges = [(x, (x+w) % q, x*w % q) for x in (1, 2, 4) for w in (3, 5, 6)]
    for f, g in [(range(q), range(q)), ([0]*q, [0]*q), (range(q), [1]*q)]:
        check(edges, q, f, g, q)
    print("binary labeling cases", total, "with internal edges", active,
          "internal edges counted", arcs, "scale checks", boxes())


if __name__ == "__main__":
    main()
