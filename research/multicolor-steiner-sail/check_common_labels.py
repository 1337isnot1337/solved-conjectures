"""Finite algebra and parameter substitutions for common-labels.md."""

from itertools import combinations, product


def linear_form(a, b, sign):
    return tuple(x + sign * y for x, y in zip(a, b))


def coordinate_checks():
    total = 0
    for j in range(1, 7):
        words = tuple(product((0, 1), repeat=j))
        for a, b in product(words, repeat=2):
            if a == b:
                continue
            i = next(r for r in range(j) if a[r] != b[r])
            for sign, x, y in product((1, -1), (0, 1), (0, 1)):
                v = linear_form(a, b, sign)
                assert abs(v[i]) == 1
                extra = x + sign * y
                shift = extra // v[i]
                assert shift in (0, -1, 1, 2)
                assert linear_form(a + (x,), b + (y,), sign) == v + (v[i] * shift,)
                total += 1
    return total


def tail_examples(r):
    """Filter out variable m+1 and all subsequent letters at substitution."""
    m = 2 + 2 * r
    tails = [tuple(int((i - j) % (2 * r) < r) for i in range(2 * r))
             for j in range(r)]
    # Nonnegative entries denote variables with zero-based indices.
    # Negative entries denote the constants -1 -> 0 and -2 -> 1.
    parameters = [-1, -2, -1]
    for j in range(m + 2):
        parameters.extend((j, -2, 0, j // 2, -1))
    truncated = parameters[:parameters.index(m)]

    def evaluate(w):
        return tuple(w[i] if i >= 0 else -1 - i for i in truncated)

    checked = 0
    for sign in (1, -1):
        edges = []
        for t in tails:
            other = tuple(1 - x for x in t) if sign == 1 else t
            edges.append((evaluate((0, 1) + t), evaluate((1, 0) + other)))
        assert len({linear_form(x, y, sign) for x, y in edges}) == 1
        assert all(next(i for i in range(len(x)) if x[i] != y[i]) ==
                   parameters.index(0) for x, y in edges)
        # Every pair of distinct vertices uses both ordered unequal letter pairs.
        for x, y in combinations([w for edge in edges for w in edge], 2):
            assert {(0, 1), (1, 0)} <= set(zip(x, y))
            checked += 1
    return checked


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    print("first-coordinate checks", coordinate_checks())
    print("incomparability checks", sum(tail_examples(r) for r in range(2, 15)))
