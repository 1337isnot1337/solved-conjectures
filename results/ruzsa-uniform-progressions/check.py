"""Finite cross-checks for the coloring theorem and the two-scale lift."""

from itertools import combinations, product
from math import factorial, gcd, lcm, prod


def list_choices():
    # Singleton lists on two copies of the seven-vertex Paley tournament.
    universe = range(7)
    subsets = [set(x) for k in range(3) for x in combinations(universe, k)]

    def points_to(i, j):
        return (j - i) % 7 in (1, 2, 4)

    def choice(x):
        return next(i for i in universe if i not in x and all(points_to(i, j) for j in x))

    choices = [choice(x) for x in subsets]
    for i, j in product(range(len(subsets)), repeat=2):
        x, y = subsets[i], subsets[j]
        left, right = choices[i], choices[j]
        assert left not in x and right not in y
        assert left not in y or right not in x
        if x.isdisjoint(y):
            assert {left, right} - (x | y)
    return len(subsets) ** 2


def digit_checks(span, base):
    # Compute the logarithm bins exactly at all integer arguments.
    modulus = factorial(span)
    assert gcd(base, modulus) == 1
    floors = [0]
    a, b, exponent = 1, 1, 0
    for value in range(1, base + 1):
        while a * (span + 1) <= value * b * span:
            a *= span + 1
            b *= span
            exponent += 1
        floors.append(exponent)
    period = floors[1 + 2 * span] + 2
    if (span + 1) ** (period - 2) != (1 + 2 * span) * span ** (period - 2):
        period += 1
    basic = [(z % modulus, 4 * span * z // base) for z in range(base)]
    full = [(basic[z], floors[z + 1] % period, floors[base - z] % period) for z in range(base)]

    checked = pairs = triples = wrapped = 0
    for step in range(base):
        # Possible signed digit gaps for an equal pair at some index spacing.
        gaps = [step * i % base for i in range(1, span + 1)]
        if not any(4 * span * abs(d) < base and d % modulus == 0
                   for g in gaps for d in (g, g - base)):
            continue
        for start in range(base):
            z = [(start + step * j) % base for j in range(span + 1)]
            checked += 1
            same = [(i, j) for i, j in combinations(range(span + 1), 2)
                    if basic[z[i]] == basic[z[j]]]
            for (a, b), (c, e) in combinations(same, 2):
                slope, rem = divmod(z[b] - z[a], b - a)
                affine = not rem and all(z[j] == z[a] + (j - a) * slope for j in (c, e))
                if full[z[a]] == full[z[b]] and full[z[c]] == full[z[e]]:
                    assert affine
                    if len({a, b, c, e}) == 3:
                        triples += 1
                    else:
                        pairs += 1
                elif not affine:
                    wrapped += 1
    assert pairs > 3 * base and triples and wrapped
    return checked, pairs, triples, wrapped


def lifting_checks():
    # Test both scales on a rational grid, including points at bin endpoints.
    total = balanced = nonconstant = 0
    for nodes in ((0, 1, 2, 3), (0, 1, 3, 4), (0, 2, 3, 5), (0, 1, 2, 3, 4, 5)):
        den = [prod(x - y for y in nodes if x != y) for x in nodes]
        weights = [lcm(*den) // x for x in den]
        assert all(sum(weights[:i]) for i in range(1, len(nodes)))
        span = nodes[-1]
        factor = lcm(*(b - a for a, b in combinations(nodes, 2)))
        bins = 4 * span * factor
        # The first grid has steps moving whole cells at the second scale.
        cells = 8 * bins if span == 3 else 5
        grid = 2 * cells if span == 3 else 2 * bins + 1

        def zero_per_label(labels):
            sums = {}
            for label, weight in zip(labels, weights):
                sums[label] = sums.get(label, 0) + weight
            return not any(sums.values())

        for step in range(grid):
            # Some pair must share a bin, so their circular distance is < 1/bins.
            gaps = [(b - a) * step % grid for a, b in combinations(nodes, 2)]
            if all(min(g, grid - g) * bins >= grid for g in gaps):
                continue
            for start in range(grid):
                x = [(start + a * step) % grid for a in nodes]
                total += 1
                labels = [(y * bins // grid, (cells * y % grid) * bins // grid) for y in x]
                if not zero_per_label(labels):
                    continue
                balanced += 1
                z = [(factor * y % grid) * cells // grid for y in x]
                assert all((v - z[0]) * nodes[1] == (z[1] - z[0]) * a
                           for a, v in zip(nodes, z))
                nonconstant += len(set(z)) > 1
                # A valid coloring with the sole repeated pair 0 and 1.
                if zero_per_label([(label, max(1, v)) for label, v in zip(labels, z)]):
                    assert len(set(z)) == 1
                    gap = nodes[1] * factor * step % grid
                    assert min(gap, grid - gap) * cells < grid
    assert 0 < nonconstant < balanced
    return total, balanced, nonconstant


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print("Local choices:", list_choices())
    for h, q in ((3, 379), (4, 1009)):
        print("Digit checks:", h, q, digit_checks(h, q))
    print("Two-scale lift:", lifting_checks())
