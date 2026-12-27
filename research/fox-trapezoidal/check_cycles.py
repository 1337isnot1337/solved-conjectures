"""Check the cycle identity against direct tree enumeration, with integer arithmetic."""

from collections import Counter
from itertools import combinations, product


def cycle(gaps, offset, reverse=False):
    """The edge opposite mark i goes from i+1 to i+2, indices taken mod 3."""
    edges = []
    for i, gap in enumerate(gaps):
        path = [(i + 1) % 3, *range(offset, offset + gap - 1), (i + 2) % 3]
        edges.extend(zip(path, path[1:]))
        offset += gap - 1
    return [(v, u) for u, v in edges] if reverse else edges


def tree_sum(a, d, reverse):
    # A tree contributing to the mixed term omits exactly two arcs on each side.
    x = cycle(a, 3)
    y = cycle(d, sum(a), reverse)
    count = len(x) + len(y) - 3
    terms = Counter()
    for p in combinations(x, len(x) - 2):
        for q in combinations(y, len(y) - 2):
            adj = [[] for _ in range(count)]
            for u, v in p + q:
                adj[u].append((v, -1))
                adj[v].append((u, 1))
            seen = {0}
            stack = [0]
            exponent = 0
            while stack:
                u = stack.pop()
                for v, power in adj[u]:
                    if v not in seen:
                        stack.append(v)
                        seen.add(v)
                        exponent += power
            # The selected edges number count - 1, so connectivity suffices.
            if len(seen) == count:
                terms[exponent] += 1
    return terms


def bracket_product(*lengths):
    poly = Counter({0: 1})
    for r in lengths:
        out = Counter()
        for exponent, value in poly.items():
            for i in range(1 - abs(r), abs(r), 2):
                out[exponent + i] += value if r > 0 else -value
        poly = out
    return poly


def formula(a, d, s):
    n = sum(a)
    poly = Counter()
    for i in range(3):
        poly.update(bracket_product(a[i], n - a[i] + s * d[i], d[i - 2], d[i - 1]))
    for j, value in bracket_product(n, *d).items():
        poly[j] -= s * value
    return poly


def triples(n):
    for a in range(1, n - 1):
        for b in range(1, n - a):
            yield a, b, n - a - b


def check(a, d, reverse):
    actual = tree_sum(a, d, reverse)
    expected = formula(a, d, -1 if reverse else 1)
    if actual != expected or not actual:
        raise AssertionError((a, d, reverse, actual, expected))
    for j in range((sum(a) + sum(d)) % 2, max(actual) + 1, 2):
        if actual[j] != actual[-j] or actual[j] < actual[j + 2]:
            raise AssertionError((a, d, reverse, j, actual))


if __name__ == "__main__":
    cases = [gaps for n in range(3, 8) for gaps in triples(n)]
    total = 0
    for a, d, reverse in product(cases, cases, (False, True)):
        check(a, d, reverse)
        total += 1
    for a, d in [((8, 1, 1), (3, 3, 3)), ((1, 1, 11), (1, 2, 8))]:
        for reverse in (False, True):
            check(a, d, reverse)
            total += 1
    print(f"Passed {total} marked cycle comparisons")
