"""Small exact cross-checks for the finite type reduction. Python 3.12, no packages."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb


def require(condition, *details):
    if not condition:
        raise AssertionError(details)


def subsets(items):
    values = tuple(items)
    for size in range(len(values) + 1):
        yield from map(frozenset, combinations(values, size))


def clean(terms):
    return {k: v for k, v in terms.items() if v}


def multiply_binomial(terms, exponent, amount, sign):
    """Add sign times z^exponent (1-z)^amount."""
    for k in range(amount + 1):
        terms[exponent + k] += sign * (-1) ** k * comb(amount, k)


def dual_numerator(bases, weights):
    """Enumerate individual copies and test independence by the spanning complement."""
    copies = [i for i, count in enumerate(weights) for _ in range(count)]
    m = len(bases[0])
    h = Counter()
    for independent in subsets(range(len(copies))):
        rest = {i for j, i in enumerate(copies) if j not in independent}
        if any(b <= rest for b in bases):
            k = len(independent)
            multiply_binomial(h, k, len(copies) - m - k, 1)
    numerator = Counter()
    for i, count in h.items():
        multiply_binomial(numerator, i, m, count)
    return clean(numerator)


def flat_numerator(bases, weights):
    ground = frozenset(range(len(weights)))
    rank = {a: max(len(a & b) for b in bases) for a in subsets(ground)}
    flats = [a for a in rank if all(rank[a | {e}] > rank[a] for e in ground - a)]
    mu = {ground: 1}
    for flat in reversed(flats[:-1]):
        mu[flat] = -sum(u for f, u in mu.items() if flat < f)
    out = Counter()
    for flat, u in mu.items():
        out[sum(weights[i] for i in ground - flat)] += u
    return clean(out), abs(mu[frozenset()])


def box_numerator(boxes):
    """Expand all signed powers in formula (3), including cancellations at ties."""
    terms = Counter()
    for s in subsets(range(len(boxes))):
        if not s:
            continue
        sides = [min(boxes[i][j] for i in s) for j in range(len(boxes[0]))]
        for mask in subsets(range(len(sides))):
            terms[sum(sides[j] for j in mask)] += (-1) ** (len(s) + 1 + len(mask))
    return clean(terms)


def monomial_numerator(boxes):
    family = set()
    for b in boxes:
        family.update(product(*(range(x) for x in b)))
    out = Counter()
    for term in family:
        multiply_binomial(out, sum(term), len(boxes[0]), 1)
    return clean(out)


def binary_bases(points, m):
    """Return the bases among the specified nonzero binary columns."""
    result = []
    for b in combinations(range(len(points)), m):
        span = {0}
        for i in b:
            span |= {v ^ points[i] for v in span}
        if len(span) == 2**m:
            result.append(frozenset(b))
    return result


def check_flats():
    runs = 0
    for p in range(1, 8):
        for m in range(1 if p == 1 else 2, p + 1):
            uniform = list(map(frozenset, combinations(range(p), m)))
            families = [uniform]
            if m == 3 and 4 <= p <= 7:
                families.append(binary_bases(list(range(1, p + 1)), m))
            for bases in families:
                for w in product((1, 2, 3), repeat=p):
                    if sum(w) > 9:
                        continue
                    expected, t = flat_numerator(bases, w)
                    require(expected == dual_numerator(bases, w), p, m, w)
                    require(expected[sum(w)] == (-1) ** m * t, p, m, w, t)
                    require(t >= p - m + 1, p, m, t)
                    if m == 2:
                        # Consecutive corners with prefix and suffix sums.
                        boxes = [(sum(w[:i]), sum(w[i:])) for i in range(1, p)]
                        require(monomial_numerator(boxes) == expected, w)
                    runs += 1
    return runs


def check_boxes():
    runs = 0
    for m in (2, 3):
        for W in range(m, m + 4):
            rows = [a for a in product(range(W + 1), repeat=m) if sum(a) == W]
            for boxes in combinations_with_replacement(rows, 3):
                terms = box_numerator(boxes)
                require(terms == monomial_numerator(boxes), boxes)
                positive = {b for b in boxes if min(b) > 0}
                require(terms.get(W, 0) == (-1) ** m * len(positive), boxes)
                runs += 1
    return runs


def check_scaling():
    # Three singleton parallel classes and a fourth of size two in U(2,4).
    w = (1, 1, 1, 2)
    bases = list(map(frozenset, combinations(range(4), 2)))
    expected, t = flat_numerator(bases, w)
    good = [(1, 4), (2, 3), (3, 2)]
    require(t == len(good) and box_numerator(good) == expected)
    for bad in [[(0, 5), *good[1:]], [good[0], good[0], good[2]]]:
        require(box_numerator(bad) != expected, bad)
    for k in (2, 3, 11):
        actual, _ = flat_numerator(bases, [k * x for x in w])
        require(actual == {k * i: v for i, v in expected.items()})
        require(actual == box_numerator([tuple(k * x for x in row) for row in good]))
    # A second staircase with the same column orders but a different sign pairing.
    # Mixing sign pairings is not licensed by the proof.
    reversed_w = tuple(reversed(w))
    other = [(sum(reversed_w[:i]), sum(reversed_w[i:])) for i in range(1, 4)]
    require(box_numerator(other) == expected)
    mixed = [tuple(x + y for x, y in zip(a, b)) for a, b in zip(good, other)]
    require(box_numerator(mixed) != flat_numerator(bases, [2 * x for x in w])[0])


if __name__ == "__main__":
    check_scaling()
    print("Weighted matroids checked:", check_flats())
    print("Box triples checked:", check_boxes())
    print("Scaling, degenerate rows, and mismatched pairing checks passed.")
