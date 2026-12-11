"""Finite checks of the configuration counts and the Skolem construction."""

from collections import Counter, defaultdict
from math import comb
from pathlib import Path


def digit_table():
    rows = {}
    for line in Path(__file__).with_name("construction.md").read_text().splitlines():
        fields = [x.strip() for x in line.strip("|").split("|")]
        if len(fields) == 2 and fields[0].isdigit():
            d = int(fields[0])
            row = tuple(map(int, fields[1].split(",")))
            rows[d] = row
            if d < 4:
                rows[8 - d] = tuple(8 - x for x in reversed(row))
    for d in range(9):
        assert rows[d][d] == d
        assert sorted(rows[d]) == list(range(9))
        assert sorted(i - x for i, x in enumerate(rows[d])) == list(range(-4, 5))
    return rows


DIGITS = digit_table()


def permute(ell, u, fixed=None):
    """The ternary default, or a base-nine permutation fixing one point."""
    if ell == 1:
        return 0
    if fixed is None:
        return (0, 2, 1)[u % 3] + 3 * permute(ell // 3, u // 3)
    return DIGITS[fixed % 9][u % 9] + 9 * permute(ell // 9, u // 9, fixed // 9)


def pair(ell, u, fixed=None):
    return 2 * ell + u, ell + permute(ell, u, fixed)


def differences(triples):
    return Counter(t[j] - t[i] for block in triples for t in [sorted(block)]
                   for j in range(3) for i in range(j))


def check_incidence(triples, pattern):
    incidence = defaultdict(list)
    for i, block in enumerate(triples):
        for v in block:
            incidence[v].append(i)
    assert len(incidence) == 2 * len(triples) + 1

    seen = set()

    def reconstruct(v, parent=-1):
        children = []
        for i in incidence[v]:
            if i != parent:
                assert i not in seen
                seen.add(i)
                children.append(tuple(sorted(reconstruct(w, i) for w in triples[i] if w != v)))
        return tuple(sorted(children))

    actual = tuple(t for t in reconstruct(0) if t != ((), ()))
    assert actual == pattern and len(seen) == len(triples)


def verify_pattern(pattern, m):
    seed = 1
    while seed < 2 * m + 1:
        seed *= 9
    k = (3 * seed * 9**m - 1) // 2
    used = []
    triples = []
    fixes = {}

    def high(d):
        return 3 * k + 1 - d

    def basic(a, b):
        return 0, high(a), high(b)

    def early_pairs():
        ell = 1
        while ell < seed:
            for u in range(ell):
                yield pair(ell, u)
            ell *= 3

    queue = []
    initial = early_pairs()
    for left, right in pattern:
        a, b = next(initial)
        used.append((a, b))
        triples.append(basic(a, b))
        queue.extend(((high(a), left), (high(b), right)))

    ell = seed
    for label, branches in queue:
        for left, right in branches:
            ell *= 9
            if label > k:
                d = 3 * k + 1 - label
                fixes[ell] = d
                a, b = pair(ell, d, d)
                i = a - b
                used.append((a, b))
                block = (i, high(a) + i, high(b) + i)
            else:
                target = ell - label
                prev = ell // 3
                x, y = pair(prev, target - 2 * prev)
                assert x == target
                used.append((x, y))
                triples.append((0, x - y, high(y)))
                fixes[ell] = 0
                a, b = pair(ell, 0, 0)
                used.append((a, b))
                block = (label, label + a - b, label + high(b))
            assert label in block
            triples.append(block)
            low, upper = sorted(set(block) - {label})
            assert 0 < low <= k < upper
            queue.extend(((low, left), (upper, right)))

    standard = len(used) == len(pattern) + m
    assert ell == seed * 9**m
    assert len({d for edge in used for d in edge}) == 2 * len(used)
    assert len({a - b for a, b in used}) == len(used)
    assert all(1 <= b < a <= 2 * k and a - b <= k for a, b in used)
    assert differences(triples) == differences(basic(*edge) for edge in used)
    positions = {d for pair_used in used for d in pair_used}
    for block in triples:
        for v in block:
            assert 0 <= v <= 3 * k
            if v > k:
                assert 3 * k + 1 - v in positions
    check_incidence(triples, pattern)
    if m <= 3:
        all_pairs = set()
        ell = 1
        while ell <= seed * 9**m:
            all_pairs.update(pair(ell, u, fixes.get(ell)) for u in range(ell))
            ell *= 3
        assert set(used) <= all_pairs
        all_blocks = triples + [basic(*p) for p in all_pairs - set(used)]
        assert len(all_blocks) == k
        assert len(set().union(*all_blocks)) == 2 * k + 1
        assert differences(all_blocks) == Counter(range(1, 3 * k + 1))
    return standard


def decoration_counts(limit):
    rooted = [1]
    types = []
    for n in range(1, limit + 2):
        j = n - 1
        pairs = sum(rooted[i] * rooted[j - i] for i in range(j + 1))
        if j % 2 == 0:
            pairs += rooted[j // 2]
        types.append(pairs // 2)
        rooted.append(multisets(types)[-1])
    return rooted, types, multisets(types[1:])


def multisets(types):
    coeff = [1] + [0] * len(types)
    for size, count in enumerate(types, 1):
        old = coeff[:]
        for t in range(1, len(types) // size + 1):
            choices = comb(count + t - 1, t)
            for i in range(len(coeff) - t * size):
                coeff[i + t * size] += choices * old[i]
    return coeff


def standard_counts(limit):
    trees = [1]
    for _ in range(limit):
        trees.append(multisets(trees)[-1])
    types = []
    for n in range(1, limit + 1):
        pairs = sum(trees[i] * trees[n - i] for i in range(n + 1))
        if n % 2 == 0:
            pairs += trees[n // 2]
        types.append(pairs // 2)
    return multisets(types)


def grow(root, hub=False):
    """Insert one triangle, using a new vane if the attachment is at the hub."""
    empty_pair = ((), ())
    extra = ((), (empty_pair,)) if hub else empty_pair
    yield tuple(sorted(root + (extra,)))
    for i, vane in enumerate(root):
        for corner in (0, 1):
            for replacement in grow(vane[corner]):
                new = tuple(sorted((replacement, vane[1 - corner])))
                yield tuple(sorted(root[:i] + (new,) + root[i+1:]))


if __name__ == "__main__":
    rooted, vane, stable = decoration_counts(10)
    assert vane == [1, 1, 3, 7, 21, 60, 189, 595, 1948, 6455, 21804]
    assert stable == [1, 1, 4, 11, 38, 119, 409, 1373, 4764, 16542, 58228]
    assert rooted[:11] == [1, 1, 2, 5, 13, 37, 111, 345, 1105, 3624, 12099]
    print("Stable counts through 10:", stable, flush=True)
    standard = standard_counts(10)
    print("Standard counts through 10:", standard, flush=True)
    assert standard == [1, 1, 4, 10, 32, 87, 262, 744, 2186, 6304, 18371]
    patterns = {()}
    total = 0
    for m in range(1, 9):
        patterns = {new for old in patterns for new in grow(old, hub=True)}
        assert len(patterns) == stable[m]
        found = sum(verify_pattern(pattern, m) for pattern in patterns)
        assert found == standard[m]
        total += len(patterns)
        print("Pendants", m, "checked", len(patterns), flush=True)
    print("Verified", total, "nonempty configurations.")
