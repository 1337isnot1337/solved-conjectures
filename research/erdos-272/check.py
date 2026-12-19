"""Finite checks for WINDOWS.md. Run with Python 3.10 or newer."""
from itertools import combinations


def is_progression(points):
    values = sorted(points)
    return bool(values) and len({b - a for a, b in zip(values, values[1:])}) <= 1


def signed_count(mask):
    size = mask.bit_count()
    answer = 1 - size + size * (size - 1) // 2
    for step in range(1, (mask.bit_length() + 1) // 2):
        triples = mask & (mask >> step) & (mask >> (2 * step))
        fours = triples & (mask >> (3 * step))
        sevens = fours & (fours >> (3 * step))
        answer -= triples.bit_count() + fours.bit_count() + sevens.bit_count()
    return answer


def check_counts(n):
    # Translation lets us assume that the least element is zero.
    progressions = {1}
    for d in range(1, n):
        code = 1
        for x in range(d, n, d):
            code |= 1 << x
            progressions.add(code)
    for mask in range(1, 1 << n, 2):
        value = signed_count(mask)
        if mask in progressions:
            assert value == (mask.bit_count() % 6 == 0), (mask, value)
        else:
            assert value > 0, (mask, value)
    print(f"Verified {1 << (n - 1)} subsets up to translation.")


def trimmed(points):
    return [points, points - {min(points)}, points - {max(points)},
            points - {min(points), max(points)}]


def check_relation():
    rows = trimmed(set(range(1, 10))) + trimmed(set(range(1, 10, 2)))
    coefficients = [1, -1, -1, 1, -1, 1, 1, -1]
    family = rows + [{3, 10}, {7, 10}]
    assert not set.intersection(*family)
    for a, b in combinations(family, 2):
        assert len(a & b) in {1, 2, 3, 4, 5, 7, 8} and is_progression(a & b)
    for size in (0, 1, 2, 3, 4, 7):
        for feature in combinations(range(1, 11), size):
            if size > 2 and not is_progression(feature):
                continue
            assert sum(c for c, row in zip(coefficients, rows)
                       if set(feature) <= row) == 0, feature
    print("Verified the nine-term dependence in a non-starred family.")


if __name__ == "__main__":
    check_counts(19)
    check_relation()
