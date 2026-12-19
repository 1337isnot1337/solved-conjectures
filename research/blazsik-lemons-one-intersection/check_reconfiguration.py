"""Direct small-board checks of the two extension lemmas. Standard library only."""
from itertools import combinations, product


def families(n, limit):
    edges = [e for r in range(2, n + 1) for e in combinations(range(n), r)]

    def generate(first, used):
        # Edges are in increasing size order. Test the one-intersection graph
        # directly, without assuming that a greedy type assignment is optimal.
        yield used
        for i in range(first, len(edges)):
            e = edges[i]
            if any(set(f) <= set(e) for f in used):
                continue
            if typeable(used + [e], []):
                yield from generate(i + 1, used + [e])

    def typeable(rows, parts):
        if not rows:
            return True
        e = rows[-1]
        for i, group in enumerate(parts):
            if all(len(set(e).intersection(f)) != 1 for f in group):
                if typeable(rows[:-1], parts[:i] + [group + [e]] + parts[i + 1:]):
                    return True
        return len(parts) < limit and typeable(rows[:-1], parts + [[e]])

    yield from generate(0, [])


def check(edges, n, k):
    def proper(c):
        return all(c[e[0]] < 0 or any(c[i] != c[e[0]] for i in e) for e in edges)

    def changes(c, indices, values):
        d = list(c)
        for i, v in zip(indices, values):
            d[i] = v
        return tuple(d)

    # Compute all completions from scratch, then check paths in each fiber.
    fibers = {p: set() for p in product(range(-1, k), repeat=n) if proper(p)}
    for c in product(range(k), repeat=n):
        if proper(c):
            for p in product(*[(-1, a) for a in c]):
                fibers[p].add(c)
    pairs = 0
    for p, fiber in fibers.items():
        assert fiber
        holes = [i for i in range(n) if p[i] < 0]
        # Quotient the test prescriptions by color permutations.
        used = list(dict.fromkeys(a for a in p if a >= 0))
        if used != list(range(len(used))):
            continue
        left = set(fiber)
        stack = [left.pop()]
        while stack:
            c = stack.pop()
            for i in holes:
                for a in range(k):
                    d = changes(c, [i], [a])
                    if d in left:
                        left.remove(d)
                        stack.append(d)
            for i, j in combinations(holes, 2):
                d = changes(c, [i, j], [c[j], c[i]])
                if d in left:
                    left.remove(d)
                    stack.append(d)
        assert not left, (edges, p)
        for i, a in enumerate(p):
            if a < 0:
                continue
            for b in range(k):
                q = changes(p, [i], [b])
                if a != b and q in fibers:
                    pairs += 1
                    assert any(
                        all(c[j] == d[j] or (c[j], d[j]) == (b, a) for j in holes)
                        for c in fiber for d in fibers[q]
                    ), (edges, p, q)
    return pairs


if __name__ == "__main__":
    for k in (2, 3, 4):
        tests = [check(edges, 4, k) for edges in families(4, k - 1)]
        print(k, "colors,", len(tests), "clutters,", sum(tests), "prescription changes")
    # On K4 minus a perfect matching, the other pair is forced to take the
    # missing color. Both of its vertices must change in Lemma 2.
    cross = [(0, 2), (0, 3), (1, 2), (1, 3)]
    good = [c for c in product(range(3), repeat=4) if all(c[i] != c[j] for i, j in cross)]
    assert [c for c in good if c[:2] == (0, 1)] == [(0, 1, 2, 2)]
    assert [c for c in good if c[:2] == (2, 1)] == [(2, 1, 0, 0)]
