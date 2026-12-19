"""Finite family constructions in BINARY.md, EXAMPLES.md and the integer proofs."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product


def turan(n, r):
    q, extra = divmod(n, r)
    return (n * n - (r - extra) * q * q - extra * (q + 1) ** 2) // 2


def clique_search(adj):
    """An independent set contributes either zero or one vertex to a clique."""

    @lru_cache(maxsize=50000)
    def has(mask, size):
        if size <= 1:
            return size == 0 or bool(mask)
        if mask.bit_count() < size:
            return False
        rest, candidates = mask, mask
        choices = set()
        while candidates:
            v = candidates.bit_length() - 1
            rest ^= 1 << v
            choices.add(mask & adj[v])
            candidates &= rest & ~adj[v]
        return has(rest, size) or any(has(neighbors, size - 1) for neighbors in choices)

    return has


def cross_check():
    """Direct enumeration on every five-vertex graph and every induced subset."""
    n = 5
    edges = list(combinations(range(n), 2))
    count = 0
    for code in range(1 << len(edges)):
        adj = [0] * n
        for z, (i, j) in enumerate(edges):
            if code >> z & 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
        search = clique_search(adj)
        omega = [0] * (1 << n)
        for mask in range(1 << n):
            vertices = [v for v in range(n) if mask >> v & 1]
            if all(adj[i] >> j & 1 for i, j in combinations(vertices, 2)):
                omega[mask] = len(vertices)
            else:
                omega[mask] = max(omega[mask ^ (1 << v)] for v in vertices)
            assert search(mask, omega[mask])
            assert not search(mask, omega[mask] + 1)
            count += 1
    print("Induced subsets compared against direct clique numbers", count)


class Graph:
    def __init__(self, n, r):
        self.n, self.r = n, r
        self.adj = [0] * n

    def join(self, x, y):
        assert x != y
        self.adj[x] |= 1 << y
        self.adj[y] |= 1 << x

    def complete(self, group):
        for x, y in combinations(group, 2):
            self.join(x, y)

    def deficit(self):
        return turan(self.n, self.r) - sum(a.bit_count() for a in self.adj) // 2

    def finish(self, h, expected):
        a = self.adj
        search = clique_search(a)

        def blocked(x, y):
            return search(a[x] & a[y], self.r - 1)

        def check(done):
            assert not search((1 << self.n) - 1, self.r + 1)
            freq = Counter(a)
            assert {v for v, m in enumerate(a) if freq[m] == 1} == expected
            for x, y in combinations(range(self.n), 2):
                if (done or y >= h) and not (a[x] >> y & 1):
                    assert blocked(x, y)

        check(False)
        for x, y in combinations(range(h), 2):
            if not (a[x] >> y & 1) and not blocked(x, y):
                self.join(x, y)
                search.cache_clear()
        check(True)
        return self.deficit()


def binary(n, p, q, star=0):
    assert not star or (q == 0 and 0 < star < p)
    g = Graph(n, 2)
    k = p + q
    x = (n - k) // 2 - q
    y = n - 2 * k - x
    for i in range(k):
        g.join(2 * i, 2 * i + 1)
    for i, j in product(range(p), range(p, k)):
        for t in [0, 1]:
            g.join(2 * i + t, 2 * j + t)
    for i in range(1, star + 1):
        g.join(1, 2 * i + 1)
    a, b = range(2 * k, 2 * k + x), range(2 * k + x, n)
    for v, w in product(a, b):
        g.join(v, w)
    singles = set(range(2 * k))
    for part, start, size in [(a, 0, p), (b, p, q)]:
        words = [0] + [1 << i for i in range(size)]
        assert len(words) <= len(part)
        for w in range(1 << size):
            if part == a and w & 1 and w & ((1 << (star + 1)) - 2):
                continue
            if w not in words:
                words.append(w)
        if part == a:
            assert len(words) == 2 ** (p - 1) + 2 ** (p - 1 - star)
        if len(part) <= len(words):
            singles.update(part)
        else:
            singles.update(part[1 : len(words)])
        for i, v in enumerate(part):
            word = words[i] if i < len(words) else 0
            for j in range(size):
                g.join(v, 2 * (start + j) + (word >> j & 1))
    assert g.deficit() == turan(n, 2) - (x + q) * (y + p) - p * q - k - star
    return g.finish(2 * k, singles)


def disjointness(n, m, second):
    g = Graph(n, 2)
    parts = [range(m + i, n, 2) for i in range(2)]
    singles = set(range(m))
    labels = {}
    for part, count in zip(parts, [2**m - 1, second]):
        assert m <= count <= len(part) - 2
        words = sorted(range(1, 2**m), key=int.bit_count)[:count]
        for i, v in enumerate(part):
            labels[v] = word = words[i] if i < len(words) else 0
            if word:
                singles.add(v)
            for j in range(m):
                if word >> j & 1:
                    g.join(v, j)
    for v, w in product(*parts):
        if not labels[v] & labels[w]:
            g.join(v, w)
    before = g.deficit()
    assert before <= turan(n, 2) - turan(n - m, 2) + second * (2**m - 1)
    assert g.finish(m, singles) == before
    return before


def many_parts(n, r, active, triangles=(), edges=(), pivots=None):
    """active lists (part, requested number of users or None for the full part)."""
    g = Graph(n, r)
    h = 0
    pivots = pivots or {}
    fixed = [set() for _ in range(r)]
    coords = [[] for _ in range(r)]
    nonusers = [set() for _ in range(r)]
    for a, b in triangles:
        assert r == 3 and a != b
        c = 3 - a - b
        g.complete(range(h, h + 3))
        coords[a].append([(h, h + 1), (h, h + 2), (h + 1, h + 2)])
        coords[b].append([(h,), (h + 1,)])
        fixed[c].add(h + 2)
        h += 3
    for a, b in edges:
        assert r == 3 and a != b
        g.join(h, h + 1)
        coords[a].append([(h,), (h + 1,)])
        fixed[b].update([h, h + 1])
        h += 2
    ordinary = [len(c) for c in coords]
    pivot = {}
    for a, count in pivots.items():
        pivot[a] = h
        h += 1
        for _ in range(count):
            names = dict(zip((i for i in range(r) if i != a), range(h, h + r - 1)))
            g.complete([pivot[a], *names.values()])
            options = []
            for b, label in names.items():
                chosen = tuple(v for v in names.values() if v != label)
                options.append(chosen)
                fixed[b].update(chosen)
            coords[a].append(options)
            nonusers[a].update(names.values())
            h += r - 1
    parts = [range(h + i, n, r) for i in range(r)]
    for a, b in combinations(parts, 2):
        for x, y in product(a, b):
            g.join(x, y)
    expected = set(range(h))
    cost = 2 * len(triangles) + len(edges)
    for i, part in enumerate(parts):
        count = active.get(i, 0)
        if count is None:
            count = len(part)
        assert count <= len(part) and count != len(part) - 1
        if i in pivots:
            cost += (r - 1) + Fraction(count * (pivots[i] - 1), len(part))
        choices = [range(len(c)) for c in coords[i]]
        words = {tuple(0 for _ in choices): None}
        for a, symbols in enumerate(choices):
            for s in symbols:
                words[tuple(s if b == a else 0 for b in range(len(choices)))] = None
        if count:
            assert len(words) <= count
            for w in product(*choices):
                if len(words) == count:
                    break
                words[w] = None
            assert len(words) == count
            expected.update(part[:count])
        else:
            assert not choices
        words = list(words)
        for j, x in enumerate(part):
            labels = set(fixed[i])
            w = words[j] if j < count else words[0]
            if i in pivot and j < count:
                labels.add(pivot[i])
            if j >= count:
                labels.update(nonusers[i])
            for b, (c, s) in enumerate(zip(coords[i], w)):
                if b < ordinary[i] or j < count:
                    labels.update(c[s])
            for v in labels:
                g.join(x, v)
    measured = (r - 1) * h
    for part in parts:
        measured -= Fraction(
            sum((g.adj[x] & ((1 << h) - 1)).bit_count() for x in part), len(part)
        )
    assert measured == cost
    return g.finish(h, expected)


if __name__ == "__main__":
    cross_check()
    print("Binary star deficits", [binary(160, 5, 0, j) for j in range(5)])
    print("Binary two-side deficits", [binary(192, 7, q) for q in [1, 4, 6, 7]])
    print("Disjointness deficits", [disjointness(160, 5, s) for s in [5, 15, 31]])
    for t in [2, 3]:
        block = [(i, (i + 1) % t) for i in range(t)]
        for row, n in enumerate([50, 96, 120]):
            tri = block * (1 if row == 0 else 2)
            binary_extra = []
            if row == 0 and t == 2:
                tri += [(0, 1)]
                binary_extra.append((1, 0))
            if row == 0 and t == 3:
                tri += [(0, 2), (1, 2)]
            if row == 2:
                tri += [(0, 1)]
                if t == 3:
                    binary_extra.append((2, 0))
            final = many_parts(n, 3, dict.fromkeys(range(t)), tri, binary_extra)
            print("Jump", t, "n", n, "deficit", final)
    print(
        "Mixed triangle and optional",
        many_parts(130, 3, {0: None, 1: 18}, [(0, 1)] * 4, pivots={1: 2}),
    )
    print(
        "Mixed three parts",
        many_parts(
            119, 3, {0: None, 1: None, 2: 14}, [(0, 1), (1, 0)] * 2, pivots={2: 4}
        ),
    )
    print("Two optional", many_parts(117, 3, {0: None, 1: 17}, pivots={0: 5, 1: 5}))
    print(
        "Four parts",
        many_parts(140, 4, {0: 14, 1: 19, 2: 22}, pivots={0: 3, 1: 3, 2: 3}),
    )
    print("Five parts", many_parts(186, 5, {0: 18, 1: 15}, pivots={0: 3, 1: 3}))
