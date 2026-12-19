"""Supplementary finite checks for the spanning cube proof. Python 3.12+."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from math import log, prod


def heights():
    # Every pattern of failures on the 3-cube at levels 0 and 1.
    n = 8
    distance = [[(x ^ y).bit_count() for y in range(n)] for x in range(n)]
    masks = [[min((r[y] for y in range(n) if m >> y & 1), default=n)
              for r in distance] for m in range(1 << n)]
    for i, j in product(range(1 << n), repeat=2):
        h = [max(0, 1 - a, 2 - b) for a, b in zip(masks[i], masks[j])]
        for x, t in enumerate(h):
            assert t > 1 or not ((i, j)[t] >> x & 1)
            for step in (1, 2, 4):
                assert abs(t - h[x ^ step]) <= 1
    return 1 << (2 * n)


def information(law, base):
    return sum(float(p) * log(p / base[x]) for x, p in law.items() if p)


def posterior():
    # A nonregular graph with an all-adjacent label on each side. Two hidden
    # labels, two provisional pairs, two observed neighbors, a selection event.
    labels = range(4)
    pairs = list(product(labels, repeat=2))
    nu = {(b, c): F(c + 1, 40) for b, c in pairs}
    joint = defaultdict(Counter)
    denominator = {}
    for alpha in pairs:
        possible = [z for z in pairs if not (set(z) & set(alpha) & {0, 1, 2})]
        denominator[alpha] = sum(nu[z] for z in possible)
        for z, w in product(possible, repeat=2):
            joint[z, w][alpha] = nu[z] * nu[w] / (16 * denominator[alpha]**2)

    prior = Counter()
    selected = Counter()
    data = defaultdict(Counter)
    for (z, w), values in joint.items():
        support = set(labels) - ((set(z) | set(w)) & {0, 1, 2})
        cost = {a: 1 / denominator[a]**2 for a in product(support, repeat=2)}
        total = sum(values.values())
        assert {a: mass / total for a, mass in values.items()} == {
            a: x / sum(cost.values()) for a, x in cost.items()
        }
        row = Counter()
        kept = F(0)
        for (i, j), mass in values.items():
            prior[i] += mass
            row[i] += mass / total
            # The height gate in the proof can use both hidden and pair data.
            if (i + z[0] + w[1]) % 3:
                kept += mass
        assert set(row) == support
        for b in (z, w):
            selected[b] += kept / 2
        # A support-preserving correction, followed by independent draws.
        law = {a: row[a] + F(a + 1, 100) for a in support}
        norm = sum(law.values())
        for x, y in product(support, repeat=2):
            data[x, y][z, w] = kept * law[x] * law[y] / norm**2

    assert all(prior[a] == F(1, 4) for a in labels)
    assert 0 < sum(selected.values()) < 1
    recovered = Counter()
    joint_base = {(z, w): nu[z] * nu[w] for z, w in product(pairs, repeat=2)}
    for (x, y), values in data.items():
        total = sum(values.values())
        pair_law = Counter()
        for (z, w), mass in values.items():
            if mass:
                assert not ({x, y} & (set(z) | set(w)) & {0, 1, 2})
            for b in (z, w):
                recovered[b] += mass / 2
                pair_law[b] += mass / (2 * total)
        full = {k: p / total for k, p in values.items()}
        assert 2 * information(pair_law, nu) <= information(full, joint_base) + 1e-12
    assert recovered == selected
    return len(joint), len(data)


def switches():
    # Integer weights before a common row normalization. Hold row zero fixed.
    rows = range(6)
    weights = (0, 1, 4, 2, 1, 3)
    p = [[weights[(j - i) % 6] for j in rows] for i in rows]
    assert all(sum(r) == 11 for r in zip(*p))

    def weight(pi):
        return prod(p[i][a] for i, a in enumerate(pi))

    def rotate(pi, walk):
        out = list(pi)
        transition = 1
        for x, y in zip(walk, walk[1:] + walk[:1]):
            out[x] = pi[y]
            transition *= p[x][pi[y]]
        return tuple(out), transition

    seen = set()
    for pi in permutations(rows):
        if pi[0] != 1 or not weight(pi):
            continue
        for tail in permutations(range(2, 6), 3):
            cy = (1,) + tail
            next_pi, forward = rotate(pi, cy)
            rev = (1,) + tail[::-1]
            orig, backward = rotate(next_pi, rev)
            assert orig == pi and next_pi[0] == 1 and next_pi[rev[1]] == pi[1]
            assert weight(pi) * forward == weight(next_pi) * backward
            if forward:
                assert (next_pi, rev) not in seen
                seen.add((next_pi, rev))
    assert seen
    return len(seen)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions")
    print("Height patterns:", heights())
    print("Pair lists and observations:", posterior())
    print("Positive weighted cycle reversals:", switches())
