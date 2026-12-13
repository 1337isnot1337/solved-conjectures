"""Check a private-neighbor exchange inequality on order-eleven induced counts."""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
from runpy import run_path


B = (168, 240, 352, 449, 386, 263, 14, 27, 60)
P = 2
ANCHORS = (1, 3)
S = (5, 20, 21, 69, 84, 132)
ADJACENT = (500746, 500746, 507832, 508302, 508302, 500929)
PAIRS = (436388, 508398, 435989, 508398, 435989, 506247, 483488, 483488)
COEFFICIENTS = {
    45051: 1, 435989: 1, 436388: 1, 483488: 2, 500746: -1, 500929: -1,
    506247: 2, 507832: -1, 508302: -1, 508398: 1,
}
# In increasing order of the ten indices above.
EXAMPLES = {
    "9866863f": ((628, 136, 22, 16, 278, 482, 20, 100, 80, 16), -66),
    "0db95ca5": ((628, 140, 22, 16, 246, 475, 20, 100, 80, 16), -23),
    "1707e288": ((628, 141, 22, 16, 243, 473, 20, 100, 80, 16), -17),
    "5478ea60": ((628, 142, 23, 16, 234, 469, 20, 100, 80, 16), -2),
}


def extend(g, mask):
    n = len(g)
    return tuple(row | ((mask >> i & 1) << n) for i, row in enumerate(g)) + (mask,)


def isomorphisms(g, h):
    """Direct labeled count, independent of the optional catalogue software."""
    order = sorted(range(len(g)), key=lambda i: -g[i].bit_count())
    targets = [[j for j, v in enumerate(h) if v.bit_count() == g[i].bit_count()]
               for i in order]

    def visit(image):
        k = len(image)
        if k == len(order):
            return 1
        return sum(visit(image + [v]) for v in targets[k] if v not in image and all(
            ((g[order[k]] >> order[j]) ^ (h[v] >> w)) & 1 == 0
            for j, w in enumerate(image)))

    return visit([])


def patterns():
    assert not (B[ANCHORS[0]] >> ANCHORS[1]) & 1
    assert all(s >> P & 1 and all(not (s >> i & 1) for i in ANCHORS) for s in S)
    x = extend(B, 0)
    yield 45051, x, 1
    for s, idx in zip(S, ADJACENT, strict=True):
        yield idx, extend(x, s | (1 << 9)), -1
    pairs = [(s, t) for s, t in combinations(S, 2) if s & t == 1 << P]
    for (s, t), idx in zip(pairs, PAIRS, strict=True):
        yield idx, extend(extend(B, s), t), 1


def check_patterns(generator):
    catalogue = None
    if generator:
        assert sha256(generator.read_bytes()).hexdigest() == (
            "2cf879fc5e5603f3a6c48f6c2e2c7b2b23e4533206c1c3b946bf1d232881145d")
        catalogue, _, aut, _ = run_path(str(generator))["build"](11)
        assert len(catalogue) == 512601 and catalogue[6523] == B
    coefficients = Counter()
    reps = {}
    for idx, g, sign in patterns():
        assert all((g[i] & g[j]).bit_count() + (g[i] >> j & 1) <= 2
                   for i, j in combinations(range(len(g)), 2))
        a = isomorphisms(g, g)
        assert a and isomorphisms(g, reps.setdefault(idx, g)) == a
        if catalogue:
            assert isomorphisms(g, catalogue[idx]) == aut[idx] == a
        coefficients[idx] += sign * a
    assert coefficients == {idx: 2*w for idx, w in COEFFICIENTS.items()}
    print("checked 15 labeled patterns and 10 coefficients")


def controls():
    # The ternary control uses Davis's degree-five representation of the 11-cycle.
    rook = [{j for j in range(9) if j != i and (i//3 == j//3 or i%3 == j%3)}
            for i in range(9)]
    pts = list(product(range(3), repeat=5))
    for poly in pts:
        a = (1, 0, 0, 0, 0)
        steps = set()
        for _ in range(11):
            steps.update([a, tuple(-x % 3 for x in a)])
            a = tuple((x - a[-1]*y) % 3 for x, y in zip((0,) + a[:-1], poly))
        if a == (1, 0, 0, 0, 0) and len(steps) == 22:
            break
    golay = [{j for j, y in enumerate(pts) if tuple((u-v) % 3 for u, v in zip(x, y)) in steps}
             for x in pts]
    for g, k in [(rook, 4), (golay, 22)]:
        v = len(g)
        assert all(i not in row and len(row) == k for i, row in enumerate(g))
        assert all((j in g[i]) == (i in g[j]) and len(g[i] & g[j]) == 2 - (j in g[i])
                   for i, j in combinations(range(v), 2))
        total = 0
        # For every nonneighbor x of 0 choose a four-site root with two replacements.
        for x in sorted(set(range(1, v)) - g[0]):
            y, z = sorted(g[0] & g[x])
            r = min(g[y] - g[x] - {x, 0})
            s = min(g[z] - g[x] - {x, 0})
            i = min(set(range(1, v)) - g[x] - g[y] - g[z] - {x, y, z, r, s})
            root = {0, r, s, i}
            assert len(root) == 4
            empty = [u for u in range(v) if u not in root and not root & g[u]]
            candidates = sorted(u for u in g[0] - root if i not in g[u] and g[u] & {r, s})
            hits = sum(len(g[u] & set(candidates)) for u in empty)
            pairs = [(u, w) for u, w in combinations(candidates, 2)
                     if w not in g[u] and root & g[u] & g[w] == {0}]
            assert x in empty and (y, z) in pairs and hits <= len(empty) + len(pairs)
            total += 1
        print(v, "vertices,", total, "rooted controls with a two-for-one exchange")


def score(values):
    return sum(w*x for w, x in zip(COEFFICIENTS.values(), values, strict=True))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser()
    parser.add_argument("--generator", type=Path, help="pinned Davis subgraph catalogue generator")
    parser.add_argument("vectors", nargs="*", type=Path, help="decimal counts in catalogue order")
    args = parser.parse_args()
    check_patterns(args.generator)
    controls()
    for digest, (values, expected) in EXAMPLES.items():
        assert score(values) == expected
        print(digest, expected)
    for path in args.vectors:
        raw = path.read_bytes()
        counts = list(map(int, raw.split()))
        assert len(counts) == 512601 and min(counts) >= 0
        digest = sha256(raw).hexdigest()
        values = tuple(counts[i] for i in COEFFICIENTS)
        if digest[:8] in EXAMPLES:
            assert values == EXAMPLES[digest[:8]][0]
        print(digest, score(values))
