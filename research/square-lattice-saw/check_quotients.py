"""Finite checks of trimming and projected visits. No asymptotic input is tested."""

from collections import Counter
from itertools import pairwise, product
from pathlib import Path
from runpy import run_path

walks = run_path(str(Path(__file__).with_name("check.py")))["walks"]


def steps(path):
    return tuple((x - a, y - b) for (a, b), (x, y) in pairwise(path))


def shift(path, offset):
    a, b = offset
    return tuple((x + a, y + b) for x, y in path)


def project(v):
    return v[0], v[1] % 3


def join(left, right, cutoff):
    # Blocks are already translated. Return the prefix and suffix cut times.
    hits = [(i, right.index(p)) for i, p in enumerate(left) if p in right]
    if any(len(left) - 1 - i > cutoff or j > cutoff for i, j in hits):
        return None
    i, j = min(hits)
    assert left[i] == right[j] and set(left[:i]).isdisjoint(right)
    return i, j


def check_trimming():
    blocks = list(walks((0, 0), limit=3))
    accepted = Counter()
    projected = 0
    for a, b, c in product(blocks, repeat=3):
        b = shift(b, a[-1])
        c = shift(c, b[-1])
        ab, bc = join(a, b, 1), join(b, c, 1)
        if ab is None or bc is None or not set(a).isdisjoint(c):
            continue
        (i, j), (k, l) = ab, bc
        assert j < k
        out = a[:i] + b[j:k] + c[l:]
        assert len(set(out)) == len(out)
        cuts = ((a, 0, i), (b, j, k), (c, l, 3))
        record = [(steps(w[:u + 1]), steps(w[v:])) for w, u, v in cuts]
        # Recover all three step words given just the output and deletion records.
        offset = 0
        for (prefix, suffix), path in zip(record, (a, b, c), strict=True):
            end = offset + 3 - len(prefix) - len(suffix)
            assert prefix + steps(out[offset:end + 1]) + suffix == steps(path)
            offset = end
        assert offset == len(out) - 1
        accepted[(i < 3, k < 3)] += 1
        if (set(map(project, a)).isdisjoint(map(project, c))
                and all(len(set(map(project, path))) == len(path)
                        for path in (a[:i] + b[j:], b[:k] + c[l:]))):
            assert len(set(map(project, out))) == len(out)
            projected += 1
    assert len(accepted) == 4 and 0 < projected < accepted.total()
    print(f"Trimmed {accepted.total()} triples, {projected} with projected separation")


def check_visits():
    # m=2. Keep the middle three times, including the endpoints of the window.
    # The ball of radius 4 contains all those visits.
    paths = list(walks((0, 0), limit=6))
    visits = [tuple(map(project, p[2:5])) for p in paths]
    counts = Counter(z for row in visits for z in row)
    pairs = Counter(pair for row in visits for pair in product(row, repeat=2))
    # Sum over ordered pairs of walks independently of the local-time formulas.
    histogram = Counter(sum(x == y for x in left for y in right)
                        for left, right in product(visits, repeat=2))
    first = sum(n * z for z, n in histogram.items())
    second = sum(n * z * z for z, n in histogram.items())
    assert first == sum(v * v for v in counts.values())
    assert second == sum(v * v for v in pairs.values())
    assert first * first <= (histogram.total() - histogram[0]) * second
    assert histogram[0] and first and second
    # Exact finite version of the periodized convolution with integer weights.
    g = Counter()
    for j in range(7):
        for path in walks((0, 0), limit=j):
            g[path[-1]] += 2 ** (6 - j)
    u = Counter()
    for x, weight in g.items():
        u[project(x)] += weight
    assert sum(v * v for v in u.values()) == sum(
        g[x] * g[y] for x, y in product(g, repeat=2)
        if x[0] + y[0] == 0 and (x[1] + y[1]) % 3 == 0
    )
    print(f"Visit pairs {histogram.total()}, sums of Z and Z² {first}, {second}")


def check_windows():
    # Work with indices only. Each join deletes up to J steps from each side.
    cutoff, margin, n, blocks = 2, 17, 100, 9
    cases = 0
    for s in range(1, blocks - 1):
        for a, b, c, d in product(range(cutoff + 1), repeat=4):
            left = s * n - a
            right = left + n - b - c
            first = left + margin - b
            last = left + n - margin - b
            assert right + (blocks - 1 - s) * n - d == blocks * n - a - b - c - d
            for i in range(1, blocks - 1):
                lo, hi = i * n + 4 * cutoff, (i + 1) * n - 4 * cutoff
                if s == i:
                    assert lo <= first < last <= hi
                else:
                    assert hi <= left or lo >= right
            cases += 1
    print(f"Disjoint-window tests {cases}")


if __name__ == "__main__":
    check_trimming()
    check_visits()
    check_windows()
