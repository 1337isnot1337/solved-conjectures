"""Exact finite tests for the block equations and unequal-probability samples."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from random import Random


def maximum_count(values):
    return max(Counter(values).values())


def degrees(edges):
    return (
        maximum_count(x for x, y, c in edges),
        maximum_count(y for x, y, c in edges),
        maximum_count((x, y) for x, y, c in edges),
    )


def moments():
    """Test (3) and (4) by enumerating samples, counting parallel edges separately."""
    alphabet = tuple(product(range(2), range(2), range(2)))
    tested = 0
    for rate1, rate2 in [(2, 3), (5, 2), (3, 4)]:
        p, q = Fraction(1, rate1), Fraction(1, rate2)
        den = (rate1 * rate2) ** 2
        trials = []
        for first, second in product(range(4), repeat=2):
            weight = (rate1 - 1) ** (2 - first.bit_count())
            weight *= (rate2 - 1) ** (2 - second.bit_count())
            trials.append((first, second, weight))
        assert sum(w for i, j, w in trials) == den
        for size in range(1, 6):
            for edges in combinations_with_replacement(alphabet, size):
                d1, d2, d = degrees(edges)
                colors = defaultdict(list)
                for edge in edges:
                    colors[edge[2]].append(edge)
                f = max(map(len, colors.values()))
                a, b, c = map(max, zip(*(degrees(v) for v in colors.values())))
                first = second = colored = 0
                for left, right, wt in trials:
                    counts = Counter(t for x, y, t in edges
                                     if left >> x & 1 and right >> y & 1)
                    total = sum(counts.values())
                    squares = sum(n * n for n in counts.values())
                    assert total * total <= squares * len(counts)
                    first += wt * total
                    second += wt * total * total
                    colored += wt * squares
                mean = p * q * size
                assert Fraction(first, den) == mean
                relative = (Fraction(second, den) - mean**2) / mean**2
                assert relative <= d / mean + d1 / (p * size) + d2 / (q * size)
                assert Fraction(colored, den) <= mean * (c + q * a + p * b + p * q * f)
                tested += 1
    return tested


def cycle_pairs():
    """Exhaust all departing choices on three inputs and an additional root."""
    inputs = list(combinations(range(3), 2))
    outputs = list(combinations_with_replacement(range(4), 2))
    reps = [101, -3, 27, 1001]
    count = 0

    def value(pair):
        i, j = pair
        return reps[i] + reps[j]

    for selected in product(outputs, repeat=len(inputs)):
        if any(pair == out for pair, out in zip(inputs, selected)):
            continue
        fibers = defaultdict(list)
        errors = {}
        for pair, out in zip(inputs, selected):
            fibers[out].append(pair)
            errors[pair] = value(pair) - value(out)
        result = []
        for out, pairs in fibers.items():
            for i, pair in enumerate(pairs):
                if len(pairs) > 1:
                    target = pairs[(i + 1) % len(pairs)]
                    error = errors[pair] - errors[target]
                else:
                    target = out
                    error = errors[pair]
                assert target != pair
                assert value(pair) == value(target) + error
                assert abs(error) <= 2 * max(map(abs, errors.values()))
                result.append(target)
        assert maximum_count(result) <= 2
        count += 1
    return count


def signed_paths():
    """A walk uses each edge error once. Test both traversal directions."""
    tested = 0
    for size in range(1, 12):
        points = [(39 * i * i - 64 * i + 31) % 109 for i in range(size + 1)]
        for signs in product([-1, 1], repeat=size):
            errors = [x - s * y for x, s, y in zip(points, signs, points[1:])]
            front = back = 0
            sign = 1
            for eps, f in zip(signs, errors):
                front += sign * f
                back = eps * (back - f)
                sign *= eps
            assert points[0] == sign * points[-1] + front
            assert points[-1] == sign * points[0] + back
            assert max(abs(front), abs(back)) <= sum(map(abs, errors))
            tested += 1
    return tested


def parking():
    """Check each permitted pivot cancellation as a formal coefficient vector."""
    colors = [0, 1, -1, 2, -2, 3, -3]

    def coordinates(c):
        return tuple((1 if c > 0 else -1) if abs(c) == j else 0 for j in (1, 2, 3))

    def combine(c, d, sign, paid):
        x, y = coordinates(c), coordinates(d)
        result = [a + sign * b for a, b in zip(x, y)]
        unpaid = [v for k, v in enumerate(result, 1) if k not in paid]
        assert sum(map(abs, unpaid)) <= 1
        # Check cancellation at signed values; zero has no coordinate.
        actual = [59, -7, 23]
        direct = sum(t * (a + sign * b) for t, a, b in zip(actual, x, y))
        assert direct == sum(z * t for z, t in zip(result, actual))

    tests = 0
    for c, d in product(colors, repeat=2):
        combine(c, d, 1, {abs(c)})
        combine(c, d, -1, {abs(d)})
        tests += 2
        if c == d:
            combine(c, d, -1, set())
            tests += 1
        # Pivot subtraction for a repeated ordered pair of colors.
        x, y = coordinates(c), coordinates(d)
        assert all(a + b - a - b == 0 for a, b in zip(x, y))
        tests += 1
    # Section 5.2 has q = 1/h, a = 1/k and m = h*k^2.
    for h in range(1, 20):
        for k in range(h, 4 * h + 1):
            q, a, m = Fraction(1, h), Fraction(1, k), h * k * k
            assert a * a * m * q == 1 and q ** 3 * m >= 1
            assert 1 / (a * q) == m * a
            assert q ** -2 <= m * a
            assert m * a * a >= 1 and m * a * q >= 1
            tests += 1
    return tests


def classify():
    """Check the four sampling patterns on tables with repeated outputs."""
    rng = Random(1593)
    cases = 0
    by_type = Counter()
    # m is square, so sqrt(m) is computed without floating-point arithmetic.
    for root in (5, 8, 12):
        m = root * root
        pairs = list(combinations(range(m), 2))
        available = list(combinations_with_replacement(range(m + m // 2), 2))
        for batch in range(12):
            regular = set(rng.sample(range(m), m // 2))
            output = defaultdict(list)
            source, target = sorted(regular)[:2]
            forced = dict(zip(sorted(regular - {source}), range(m, m + m // 2)))
            for pair in pairs:
                if rng.randrange(3):
                    uv = rng.choice(available)
                else:
                    uv = (0, rng.randrange(m, m + m // 2))
                if batch == 0:
                    if source in pair and set(pair) <= regular:
                        partner = next(iter(set(pair) - {source}))
                        uv = (target, forced[partner])
                    elif target in uv and uv[1] >= m:
                        uv = (1, 1)
                if uv == pair:
                    uv = (1, 1)
                output[uv].append(pair)
            table = {}
            for uv, inputs in output.items():
                for i, pair in enumerate(inputs):
                    table[pair] = inputs[(i + 1) % len(inputs)] if len(inputs) > 1 else uv
            assert maximum_count(table.values()) <= 2
            for i in regular:
                rows = [table[min(i, j), max(i, j)] for j in regular if j != i]
                both = [e for e in rows if set(e) <= regular]
                freq = Counter(x for e in both for x in set(e))
                chosen = [min(e, key=lambda x: freq[x]) for e in both]
                assert len(chosen) == len(both)
                if chosen:
                    assert maximum_count(chosen) <= 4 * root
                mixed = [(x if x in regular else y, y if x in regular else x)
                         for x, y in rows if (x in regular) != (y in regular)]
                load = Counter(u for u, v in mixed)
                light = [u for u, v in mixed if load[u] <= 4 * root]
                heavy = [v for u, v in mixed if load[u] > 4 * root]
                if light:
                    assert maximum_count(light) <= 4 * root
                if heavy:
                    assert maximum_count(heavy) <= root
                outside = [e for e in rows if not set(e).intersection(regular)]
                assert len(both) + len(light) + len(heavy) + len(outside) == len(rows)
                by_type.update(k for k, entries in enumerate((both, outside, light, heavy))
                               if entries)
                cases += 1
    assert set(by_type) == {0, 1, 2, 3}
    return cases


if __name__ == "__main__":
    print("Multigraph moment tests:", moments())
    print("Departing tables:", cycle_pairs())
    print("Signed paths:", signed_paths())
    print("Coordinate and sampling checks:", parking())
    print("Classifications:", classify())
