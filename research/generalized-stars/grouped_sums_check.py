"""Finite checks of grouped-sums.md. Use Python 3.10 or newer."""

from itertools import permutations, product
from math import prod

from examples import bound


def partitions(budget, minimum=2):
    """All nondecreasing group sizes, leaving any unused positions free."""
    for k in range(minimum, budget + 1):
        yield (k,)
        for rest in partitions(budget - k, k):
            yield (k,) + rest


def independent():
    """Enumerate coordinate orders with uneven degrees on the active interval."""
    patterns = orders = 0
    for r in range(2, 8):
        for sizes in partitions(r):
            h = r - 2 * len(sizes) + 1
            allowed = range(min(sizes) - 1, h + 1)
            d = [1] + [2 + (7 * i + r) % 5 if i in allowed else 1 for i in range(1, r)]
            widths = [min(d[k - 1 : h + 1]) for k in sizes]
            labels = [i for i, k in enumerate(sizes) for _ in range(k)]
            labels.extend([-1] * (r - sum(sizes)))
            patterns += 1
            for order in permutations(labels):
                counts = list(sizes)
                for j, i in enumerate(order, 1):
                    if i == -1:
                        continue
                    counts[i] -= 1
                    if counts[i] == 1:
                        assert j in allowed and widths[i] <= d[j]
                        assert i in order[j:]
                        break
                else:
                    raise AssertionError((sizes, order))
                orders += 1
    return patterns, orders


def adjacent():
    """The suffix after split m-1 is determined up to permuting the pairs.

    Test all possibilities for the group containing position m, including
    the two possible comparisons between the class and subclass widths.
    """
    profiles = cases = 0
    for m in range(4, 65, 2):
        for triple, zero in product(range(4), range(m - 1)):
            # zero, one, two count pairs with that many entries left.
            two = m - triple - (m - 2 - zero)
            one = m - 2 - zero - two
            if min(one, two) < 0:
                continue
            tail = [triple] + [0] * zero + [1] * one + [2] * two
            assert sum(tail) == m and len(tail) == m - 1
            indices = ([0] if triple else []) + ([1 + zero] if one else [])
            if two:
                indices.append(m - 2)
            for first in indices:
                profiles += 1
                after = tail.copy()
                after[first] -= 1
                for a, b in product(range(2, 8), repeat=2):
                    j = min(a, b)
                    assert 2 * (b // j) * j >= b
                    # A completed group reveals the class. A completed pair
                    # also reveals the subclass used by every other pair.
                    def width(t, i):
                        if i != 0 and 0 in t[1:]:
                            return j
                        return b if 0 in t else a * b

                    early = any(size == 1 and width(tail, i) <= (a if i == first else a * b)
                                for i, size in enumerate(tail))
                    late = any(size == 1 and width(after, i) <= b
                               for i, size in enumerate(after))
                    assert early or late, (m, tail, first, a, b)
                    cases += 1
    return profiles, cases


def common(r, n, d):
    """Earlier common-index terms, omitting every inapplicable b."""
    return max((n**c * prod(d[c - 1:b])**b *
                prod(d[i]**i for i in range(c - 1))
                for b in range(1, r) for c in [r - b] if prod(d[c - 1:b]) > 1),
               default=0)


def comparisons():
    exact = families = 0
    for x in (2, 3, 5):
        for p in range(2, 7):
            for r in range(p * (p + 1), 51):
                length = r - 3 * p + 2
                n = x**((p + 1) * length - p + 1)
                d = [x if p <= i <= r - 2 * p + 1 else 1 for i in range(1, r)]
                old_cap = n**(r - p - 1) * prod(d)**(p + 1)
                new = n**(r - p) * x**p
                assert n >= 2 * r and prod(d) < n
                assert common(r, n, d) <= old_cap and x * old_cap == new
                if r <= 8:
                    assert bound(r, n, d) <= old_cap
                    exact += 1
                families += 1
        for m in range(4, 65, 2):
            r = 2 * m - 1
            n = x**(m + 2)
            d = [x if i in (m - 1, m) else 1 for i in range(1, r)]
            old = max(n**(m - 1) * x**(2 * m), n**m * x**(m - 1),
                      n**(m - 1) * x**(2 * m - 1))
            assert n >= 2 * r and prod(d) < n
            assert common(r, n, d) <= old and x * old == n**m * x**m
            if m == 4:
                assert bound(r, n, d) == old
                exact += 1
            families += 1
        n = x**10
        d = [1, x, x**2, x**2, 1, 1]
        assert n**5 * min(d[1:4]) * min(d[2:4]) == x**53
        assert n**5 * min(d[1:4])**2 == x**52
        assert bound(7, n, d) == x**51 and common(7, n, d) == x**47
        exact += 1
        families += 1
        a, b, n = x**3, x, x**10
        d = [1, 1, a, b, 1, 1]
        value = n**4 * a**2 * b
        assert value == x**47
        assert value > max(bound(7, n, d), common(7, n, d), n**4 * a * b**2 * min(a, b))
        exact += 1
        families += 1
    return families, exact


if __name__ == "__main__":
    print("Independent group patterns and orders", independent())
    print("Adjacent suffix profiles including the next group, and tests", adjacent())
    print("Parameter comparisons and direct polynomial evaluations", comparisons())
