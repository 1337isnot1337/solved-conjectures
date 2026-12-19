"""Small checks for the shift spaces over F_5 and interpolation over F_13."""

from collections import defaultdict
from itertools import combinations, product


def add(u, v, p=5):
    return tuple((a + b) % p for a, b in zip(u, v, strict=True))


def scale(t, v, p=5):
    return tuple(t * a % p for a in v)


def multiply(u, v):
    # Homogeneous quadratics, in the order X^2, Y^2, Z^2, XY, XZ, YZ.
    squares = tuple(a * b for a, b in zip(u, v, strict=True))
    mixed = tuple(u[i] * v[j] + u[j] * v[i] for i, j in combinations(range(3), 2))
    return tuple(x % 5 for x in squares + mixed)


def spaces():
    # One fixed color i=0 with linear form X, then four other colors.
    forms = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1), (1, 2, 3)]
    result = []
    for color, form in enumerate(forms):
        polynomials = {multiply(form, u) for u in product(range(5), repeat=3)}
        result.append({a + scale(color, a) for a in polynomials})
    return result


def quotient(x):
    # Remove the three coordinates X^2, XY, XZ of the first polynomial.
    return x[1:3] + x[5:]


def check_shifts():
    base, *others = spaces()
    n = len(base)
    assert n == 125
    shifts = defaultdict(list)
    images = []
    for direction in others:
        image = {quotient(t) for t in direction}
        assert len(direction) == len(image) == n
        images.append(image)
        for t in direction:
            shifts[quotient(t)].append(t)
    assert all(len(u & v) <= 5 for u, v in combinations(images, 2))
    zero = (0,) * 9
    assert len(shifts.pop(zero)) == len(others)
    assert all(1 <= len(options) <= 2 for options in shifts.values())

    # For each quotient difference and every translate of a representative
    # by L_i, enumerate the possible decompositions into L_i and L_j.
    # The second term must be one of the predicted translations.
    union = set.union(*others)
    candidates = defaultdict(set)
    for t in union:
        candidates[quotient(t)].add(t)
    count = 0
    for delta, options in shifts.items():
        for t in options:
            assert quotient(t) == delta
        for a in base:
            w = add(options[0], a)
            observed = {t for t in candidates[delta] if add(w, scale(-1, t)) in base}
            assert observed == set(options)
            count += 1
    return count


def check_interpolation():
    # Six points in the quadratic interpolation triangle and two distinct
    # projective lines through each, no line reused among the twelve.
    p = 13
    points = [(x, y, 1) for x in range(3) for y in range(3 - x)]
    lines = set()
    rows = []
    for i, (x, y, z) in enumerate(points):
        for slope in (2 * i, 2 * i + 1):
            line = (slope, -1, (y - slope * x) % p)
            assert line not in lines
            lines.add(line)
            assert (line[0] * x + line[1] * y + line[2] * z) % p == 0
        rows.append((x*x, y*y, z*z, x*y, x*z, y*z))
    for j in range(6):
        pivot = next(i for i in range(j, 6) if rows[i][j] % p)
        rows[j], rows[pivot] = rows[pivot], rows[j]
        rows[j] = scale(pow(rows[j][j], -1, p), rows[j], p)
        for i in range(6):
            if i != j:
                rows[i] = add(rows[i], scale(-rows[i][j], rows[j], p), p)
    assert rows == [tuple(int(i == j) for i in range(6)) for j in range(6)]


if __name__ == "__main__":
    check_interpolation()
    print(f"Interpolation passed. Checked {check_shifts()} translated differences.")
