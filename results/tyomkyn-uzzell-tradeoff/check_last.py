"""Evaluate LAST.md and compare against direct counts. Standard library."""

from collections import Counter
from itertools import product
from math import isqrt
from pathlib import Path
from runpy import run_path
from typing import NamedTuple

Graph = run_path(str(Path(__file__).with_name("check_examples.py")))["Graph"]


class Option(NamedTuple):
    score: int
    p: int
    q: int
    X: int
    i: int = 0
    j: int = 0
    g: int = 0


def sigma(x, u):
    return x if x <= u else u - 1


def capacity(p, i):
    return (1 << (p - 1)) + (1 << (p - 1 - i))


def best(n, m, budget):
    """Return a maximizing construction. Formula assumes sufficiently large n."""
    ell = n.bit_length() - 1
    options = []
    for k, p in product([m, m + 1], [ell - 1, ell]):
        q = k - p
        assert q >= 1
        u, v = 1 << p, 1 << q
        offset = n * n // 4 - p * q - k - budget

        def interval(cost, k=k, offset=offset):
            radius = (n - k) ** 2 - 4 * (offset + cost)
            if radius < 0:
                return None
            right = (n - k + isqrt(radius)) // 2
            left = max(n - k - right, (n + 2) // 3)
            right = min(right, 2 * n // 3)
            return (left, right) if left <= right else None

        for i, j in product(range(p), range(q)):
            if bounds := interval(-i - j):
                cap = capacity(p, i)
                x = min(max(bounds[0], cap + q), bounds[1])
                s = 2 * k + sigma(x - q, cap) + capacity(q, j) - 1
                options.append(Option(s, p, q, x, i, j))
        if k == m:

            def extra(g, v=v):
                return interval(g * (v // 2 - 1) + g.bit_length())

            end = min(u - 1, n // 8)
            low, high = -1, end + 1
            while high - low > 1:
                g = (low + high) // 2
                bounds = extra(g)
                if bounds and bounds[1] >= u + q + g:
                    low = g
                else:
                    high = g
            for g in (low, high):
                if 0 <= g <= end and (bounds := extra(g)):
                    x = min(max(bounds[0], u + q + g), bounds[1])
                    s = 2 * k + g + sigma(x - q - g, u) + v - 1
                    options.append(Option(s, p, q, x, g=g))
    return max(options)


def words(p, i):
    """Sort by size so all required small sets come first."""
    star = ((1 << i) - 1) << 1
    return sorted(
        (w for w in range(1 << p) if not (w & 1 and w & star)),
        key=int.bit_count,
    )


def slow(n, m, budget):
    ell = n.bit_length() - 1
    maximum = 0
    for k, p in product([m, m + 1], [ell - 1, ell]):
        q = k - p
        left = [len(words(p, i)) for i in range(p)]
        right = [len(words(q, j)) for j in range(q)]
        for X in range((n + 2) // 3, 2 * n // 3 + 1):
            deficit = n * n // 4 - X * (n - k - X) - k - p * q
            for i, j in product(range(p), range(q)):
                if deficit - i - j <= budget:
                    score = sigma(X - q, left[i]) + right[j] - 1 + 2 * k
                    maximum = max(maximum, score)
            if k == m:
                for g in range(min(left[0], 1 + n // 8)):
                    extra = g * (right[0] // 2 - 1) + g.bit_length()
                    if deficit + extra <= budget:
                        score = sigma(X - q - g, left[0]) + right[0] - 1 + 2 * k + g
                        maximum = max(maximum, score)
    return maximum


def assign(part, alphabet, shift, singles):
    assert len(part) >= 1
    if len(part) <= len(alphabet):
        singles.update(part)
    else:
        singles.update(part[1 : len(alphabet)])
    return {
        v: (alphabet[i] << shift) if i < len(alphabet) else 0
        for i, v in enumerate(part)
    }


def graph_test(n, option):
    score, p, q, X, i, j, g = option
    k = p + q
    base = n * n // 4 - X * (n - k - X) - k - p * q
    graph = Graph(n, 2)
    if g == 0:
        outside = 2 * k
        expected = set(range(outside))
        color = [0, 1] * k
        for z in range(k):
            graph.join(2 * z, 2 * z + 1)
        for start, size in [(0, i), (p, j)]:
            for w in range(start + 1, start + size + 1):
                graph.join(2 * start + 1, 2 * w + 1)
                color[2 * w], color[2 * w + 1] = 1, 0
        for a, b in product(range(2 * p), range(2 * p, outside)):
            if color[a] != color[b]:
                graph.join(a, b)
        left, right = range(outside, outside + X - q), range(outside + X - q, n)
        for a, b in product(left, right):
            graph.join(a, b)
        assert len(left) >= p + 1 and len(right) > capacity(q, j)
        for group, start, size, star in [(left, 0, p, i), (right, p, q, j)]:
            for a, w in assign(group, words(size, star), 0, expected).items():
                for z in range(size):
                    graph.join(a, 2 * (start + z) + (w >> z & 1))
        assert graph.deficit() == base - i - j
    else:
        assert not i and not j
        outside = k
        left, right = range(k, k + X), range(k + X, n)
        a0, a1 = left[: X - q - g], left[X - q - g :]
        b0, b1 = right[:-p], right[-p:]
        assert len(a0) >= 1 + p + p * (p - 1) // 2 and len(b0) > 1 << q
        expected = set(range(k)) | set(a1) | set(b1)
        labels = assign(a0, words(p, 0), 0, expected)
        labels.update(assign(b0, words(q, 0), p, expected))
        for z in range(q):
            labels[a1[z]] = 1 << (p + z)
        for z in range(p):
            labels[b1[z]] = 1 << z
        length = g.bit_length()
        for vertex, word in zip(a1[q:], words(length, 0)[1:], strict=False):
            labels[vertex] = (1 << p) | word
        for a, b in product(range(p), range(p, k)):
            if a >= length or b > p:
                graph.join(a, b)
        for vertex, word in labels.items():
            for z in range(k):
                if word >> z & 1:
                    graph.join(vertex, z)
        for a, b in product(left, right):
            if not labels[a] & labels[b]:
                graph.join(a, b)
        assert graph.deficit() == base + g * ((1 << (q - 1)) - 1) + length
        outside = 0  # This graph must already be saturated.
    assert len(expected) == score
    cost = graph.deficit()
    assert graph.finish(outside, expected) <= cost
    return cost


def shortfall_tests():
    # All ordered choices of three to five nonempty neighborhoods into a
    # three-element independent cover. Keep those satisfying the cover bound.
    q = 3
    v = 1 << q
    count = 0
    for d in range(q, q + 3):
        for labels in product(range(1, v), repeat=d):
            gaps = [sum(bool(x & t) for x in labels) - t.bit_count() for t in range(v)]
            if min(gaps) < 0:
                continue
            r = sum(x.bit_count() >= 2 for x in labels)
            floor = (d - q) * (v // 2) + r * (v // 4)
            # For each possible number of distinct words drop the largest gaps.
            for b in range(v + 1):
                assert sum(sorted(gaps)[:b]) >= floor - (v - b) * d
                count += 1
    print("Shortfall comparisons", count)


def exercise_stars():
    n, p, q, X = 128, 6, 4, 60
    for i, j in product(range(p), range(q)):
        score = 2 * (p + q) + sigma(X - q, capacity(p, i)) + capacity(q, j) - 1
        graph_test(n, Option(score, p, q, X, i, j))
    print("Star pairs including two nonempty stars", p * q)


def comparisons():
    counts = Counter()
    orders = [
        144,
        156,
        167,
        174,
        192,
        199,
        203,
        213,
        238,
        251,
        255,
        256,
        257,
        258,
        259,
        261,
        267,
        269,
        279,
        300,
        316,
        376,
        411,
        479,
        511,
        512,
        519,
        529,
        574,
        630,
        659,
        711,
    ]
    tested = 0
    for n in orders:
        for a, b in [(19, 25), (4, 5), (5, 6)]:
            # Exact integer floors for these moderate orders.
            m = (pow(n, 2 * a).bit_length() - 1) // b
            budget = (pow(n, a * n).bit_length() - 1) // b
            result = best(n, m, budget)
            score, p, q, X, i, j, g = result
            assert score == slow(n, m, budget)
            tested += 1
            if n - (p + q) - X - p <= capacity(q, j):
                # The asymptotic formula presumes space for the second alphabet.
                counts["arithmetic only"] += 1
                continue
            assert graph_test(n, result) <= budget
            counts[
                "extra"
                if g
                else "second star"
                if j
                else "first star"
                if i
                else "matching"
            ] += 1
    print("Evaluator comparisons", tested)
    print("Cases by construction and arithmetic-only cases", dict(counts))


if __name__ == "__main__":
    shortfall_tests()
    exercise_stars()
    comparisons()
