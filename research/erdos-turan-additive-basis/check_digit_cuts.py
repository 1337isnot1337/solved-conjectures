"""Finite checks for DIGIT-CUTS.md. Use --svd to include NumPy diagnostics."""
import argparse
from collections import Counter
from itertools import combinations, permutations, product
from math import prod
from random import Random


def blocks(word, cuts):
    return tuple(word[i:j] for i, j in zip((0,) + cuts, cuts + (len(word),)))


def corners(left, right):
    return set(product(*zip(left, right)))


def check_box(words, counts, cuts, stats):
    """Check the entropy/box inequality exactly at all nonempty thresholds."""
    n = len(words)
    h = len(cuts) + 1
    vertices = {blocks(x, cuts): x for x in words}
    weights = {}
    for cut in cuts:
        rows = Counter(x[:cut] for x in words)
        cols = Counter(x[cut:] for x in words)
        for x in words:
            weights[x] = min(weights.get(x, n), rows[x[:cut]] * cols[x[cut:]])
    all_boxes = []
    for x, y in product(vertices, repeat=2):
        box = corners(x, y)
        if box <= vertices.keys():
            all_boxes.append((x, y))
            if len(box) == 2**h:
                target = words[vertices[x]] + words[vertices[y]]
                assert counts[target] >= 2**h
                for z in box:
                    other = tuple(b if a == c else a for a, b, c in zip(x, y, z))
                    assert words[vertices[z]] + words[vertices[other]] == target
                stats["nondegenerate"] += 1
    d = (h - 1) * (2**h - 2)
    for threshold in set(weights.values()):
        subset = {z for z, x in vertices.items() if weights[x] >= threshold}
        k = len(subset)
        inside = sum(corners(x, y) <= subset for x, y in all_boxes)
        # beta_S >= (s*t)^D, where s=k/n and t=threshold/n.
        assert inside * (n*n)**d >= k*k * (k * threshold)**d
        # Stronger entropy bound before using s*t.  The product of the
        # marginal probabilities, divided by 1/k, has a geometric mean.
        sizes = [Counter(z[i] for z in subset) for i in range(h)]
        num = prod(c**c for freq in sizes for c in freq.values())
        den = k ** (k * (h - 1))
        assert num * (n*n)**(k*(h-1)) >= den * (k*threshold)**(k*(h-1))
        assert inside**k * den**(2**h - 2) >= k**(2*k) * num**(2**h - 2)
        stats["thresholds"] += 1
    stats["partitions"] += 1


def check(b, length, perm, subset, stats, np):
    words = {}
    for a in subset:
        x = tuple(a // b**i % b for i in perm)
        words[x] = a
    n = len(words)
    counts = Counter(a + b_ for a in subset for b_ in subset)
    energy = sum(c*c for c in counts.values())
    # Collision entropy on fibres, for every possible selection of digits.
    # exp(-s/162) <= (162/163)^s.
    for size in range(1, length+1):
        for pos in combinations(range(length), size):
            bins = Counter(tuple(x[i] for i in pos) for x in words)
            assert max(bins.values())**4 * 163**size <= 2 * b**length * energy * 162**size
            stats["fibres"] += 1
    cuts = tuple(range(1, length))
    swaps = {}
    for j in cuts:
        hits = {}
        rows = Counter(x[:j] for x in words)
        cols = Counter(x[j:] for x in words)
        gram = Counter()
        for x, y in product(words, repeat=2):
            if x[j:] == y[j:]:
                gram[x[:j], y[:j]] += 1
            u, v = x[:j] + y[j:], y[:j] + x[j:]
            if u in words and v in words:
                assert words[u] + words[v] == words[x] + words[y]
                hits[x, y] = (u, v)
        swaps[j] = hits
        assert sum(c*c for c in gram.values()) == len(hits)
        if np is not None:
            left = {x: i for i, x in enumerate(rows)}
            right = {x: i for i, x in enumerate(cols)}
            mat = np.zeros((len(left), len(right)))
            score = np.zeros_like(mat)
            for x in words:
                p, q = x[:j], x[j:]
                mat[left[p], right[q]] = 1
                score[left[p], right[q]] = min(n, rows[p] * cols[q])
            sig = np.linalg.svd(mat, compute_uv=False)
            assert abs(sum(sig**4) - len(hits)) < 1e-6
            for t in set(score[score > 0]):
                light = mat * (score < t)
                assert np.linalg.norm(light, 2)**2 <= t + 1e-7
                good = (score >= t).sum()
                for r, mass in enumerate(np.cumsum(sig**2), start=1):
                    assert mass <= (good**0.5 + (r*t)**0.5)**2 + 1e-7
                    stats["svd"] += 1
        stats["cuts"] += 1
    for num in range(1, len(cuts)+1):
        for sub in combinations(cuts, num):
            # Count duplicate images by adjacent agreements in this sublist.
            total = sum(len(swaps[j]) for j in sub)
            distinct = len({(xy, uv) for j in sub for xy, uv in swaps[j].items()})
            repeated = sum(sum(uv == swaps[j].get(xy) for xy, uv in swaps[i].items())
                           for i, j in zip(sub, sub[1:]))
            assert total == distinct + repeated
            assert distinct <= energy
            if num <= 3:
                check_box(words, counts, sub, stats)
            stats["sublists"] += 1
    stats["prefixes"] += 1


def check_paths(stats):
    """Sample layered languages, then test *all* pairs of accepted words.

    The path for a word is chosen once, even when several paths accept it.
    """
    rng = Random(28336)
    for trial in range(36):
        length = 5
        width = 2 + trial % 2
        perm = rng.sample(range(length), length)
        edges = [{(s, bit, t) for s in range(width) for t in range(width)
                  for bit in range(2) if rng.random() < 0.43}
                 for _ in range(length)]
        runs = [((), (s,)) for s in range(width)]
        for layer in edges:
            runs = [(word + (digit,), path + (t,)) for word, path in runs
                    for s, digit, t in sorted(layer) if s == path[-1]]
        paths = {}
        for word, path in runs:
            if word in paths:
                stats["extra_paths"] += 1
            paths[word] = path
        if not paths:
            continue
        values = {word: sum(bit << j for bit, j in zip(word, perm)) for word in paths}
        counts = Counter(a + b for a in values.values() for b in values.values())
        for ends in [(0, 1, 2, 3, 4, 5), (0, 2, 4, 5), (0, 1, 4, 5)]:
            total = 0
            for x, y in product(paths, repeat=2):
                starts = [i for i, j in zip(ends, ends[1:])
                          if paths[x][i] == paths[y][i] and x[i:j] != y[i:j]]
                stops = starts[1:] + [length]
                images = set()
                for flags in product(range(2), repeat=len(starts)):
                    a, b = list(x), list(y)
                    for i, j, exchange in zip(starts, stops, flags):
                        if exchange:
                            a[i:j], b[i:j] = b[i:j], a[i:j]
                    u, v = tuple(a), tuple(b)
                    assert u in paths and v in paths
                    assert values[u] + values[v] == values[x] + values[y]
                    images.add((u, v))
                assert len(images) == 2**len(starts) <= counts[values[x] + values[y]]
                total += len(images)
                stats["path_pairs"] += 1
                stats["max_marks"] = max(stats["max_marks"], len(starts))
            assert total <= sum(c*c for c in counts.values())
            stats["path_partitions"] += 1
    assert stats["max_marks"] >= 3 and stats["extra_paths"] > 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--svd", action="store_true", help="also check singular values with NumPy")
    args = parser.parse_args()
    np = None
    if args.svd:
        import numpy as np
    stats = Counter()
    for mask in range(1, 256):
        for perm in permutations(range(3)):
            check(2, 3, perm, [x for x in range(8) if mask >> x & 1], stats, np)
    rng = Random(280379)
    for b, length in [(2, 4), (2, 5), (3, 3), (3, 4)]:
        universe = range(b**length)
        for i in range(20):
            k = min(16, len(universe)) if i == 0 else rng.randint(2, min(15, len(universe)))
            chosen = list(range(k)) if i == 0 else rng.sample(universe, k)
            check(b, length, rng.sample(range(length), length), chosen, stats, np)
    assert stats["prefixes"] == 1610 and stats["nondegenerate"] > 0
    check_paths(stats)
    print("Passed", dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
