"""Exact checks for the bounded-gaps constructions. Python standard library."""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import comb, factorial, prod


def require(test, message):
    if not test:
        raise AssertionError(message)


def grid_checks():
    """Coarse bins of all ordered samples without replacement from a letter."""
    letters = 0
    for b in range(1, 6):
        hist = {(parity, j): Counter() for parity in (0, 1) for j in range(1, 4)}
        size = 3 * b**4
        for c, *u in product(range(1, 4), *[range(b)] * 4):
            v = [5 * x + i for i, x in enumerate(u, 1)]
            even, odd = v[:1], v[1:] if c == 3 else []
            for parity, points in enumerate((even, odd)):
                require(len(set(points)) == len(points)
                        and all(0 < t < 5 * b for t in points),
                        "coincidence or boundary point")
                for j in range(1, 4):
                    for tup in permutations(points, j):
                        hist[parity, j][tuple(x // 5 for x in tup)] += 1
        for j in range(1, 4):
            for key in product(range(b), repeat=j):
                even = hist[0, j][key] * b**j
                odd = hist[1, j][key] * b**j
                require(even == (size if j == 1 else 0), "even factorial moment")
                require(even + odd == 2 * size, "parity sum")
        letters += size
    print(f"Grid alphabets checked on {letters} letters, orders 1 to 3.")


def determinant_checks():
    """Use the monomial Gram matrix and Poisson raw moments, without Charlier recursion."""
    cases = 0
    for a in [Fraction(1, 3), Fraction(7, 2), *map(Fraction, range(1, 11))]:
        moments = [Fraction(1)]
        for n in range(21):
            moments.append(a * sum(comb(n, j) * moments[j] for j in range(n + 1)))
        for m in range(11):
            gram = [[moments[i + j + 1] - moments[i + j] for j in range(m + 1)]
                    for i in range(m + 1)]
            det = Fraction(1)
            for i in range(m + 1):
                row = next((h for h in range(i, m + 1) if gram[h][i]), None)
                if row is None:
                    det = 0
                    break
                if row != i:
                    gram[i], gram[row] = gram[row], gram[i]
                    det = -det
                det *= gram[i][i]
                for h in range(i + 1, m + 1):
                    ratio = gram[h][i] / gram[i][i]
                    for j in range(i + 1, m + 1):
                        gram[h][j] -= ratio * gram[i][j]
            norm = prod(factorial(j) * a**j for j in range(m + 1))
            require(det == norm * a**m * (a - m - 1), "Gram determinant")
            cases += 1
    print(f"Checked {cases} monomial Gram determinants.")


def interpolation(nodes, mean, run):
    require(list(nodes) == sorted(set(nodes)) and nodes[0] > 0, "nodes")
    coeff = [Fraction(prod(j for j in nodes if i != j),
                      prod(j - i for j in nodes if i != j)) for i in nodes]
    for power in range(len(nodes)):
        value = sum(b * j**power for j, b in zip(nodes, coeff))
        require(value == int(power == 0), "interpolation moment")
    ratios = {j: b * factorial(j) / mean**j for j, b in zip(nodes, coeff)}
    require(10 * run * max(map(abs, ratios.values())) <= 1, "size bound")
    return coeff, ratios


def interpolation_checks():
    # A finite instance below the asymptotic lemma's sufficient range.
    nodes = [
        5, 8, 10, 12, 14, 16, 18, 19, 21, 23, 25, 27, 29, 31, 32, 34,
        36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66,
        68, 71, 73, 75, 77, 80, 82, 84, 87, 89, 92, 94, 97, 99, 102, 105,
        107, 110, 113, 116, 119, 122, 126, 129, 133, 136, 140, 144, 149,
        154, 160, 167,
    ]
    require(len(nodes) == 64, "node count")
    interpolation(nodes, mean=57, run=64)
    print("Checked all powers through 63 and all 64 cost bounds at mean 57.")


def correction_checks():
    """Check a signed correction and three successive overlapping runs."""
    nodes = range(1, 5)
    run, length = 3, 5
    coeff, ratios = interpolation(nodes, mean=128, run=run)
    ratios[0] = Fraction(-1)
    mass = Counter()
    mass[(0,) * run] = -1
    for count, b in zip(nodes, coeff):
        for assignment in product(range(run), repeat=count):
            counts = tuple(assignment.count(i) for i in range(run))
            mass[counts] += b / run**count
    for powers in product(range(4), repeat=run):
        if sum(powers) <= 3:
            value = sum(w * prod(n**p for n, p in zip(z, powers)) for z, w in mass.items())
            require(value == 0, "signed moment")
    # Capping each coordinate at 5 preserves all run tests and all ratios.
    current = {y: Fraction(1) for y in product(range(6), repeat=length)}
    step = Fraction(1, 4 * run)
    for i in range(length + 1 - run):
        updated = {}
        for y, f in current.items():
            reset = y[:i] + (0,) * run + y[i + run:]
            total = sum(y[i:i + run])
            g = f + ratios.get(total, 0) * current[reset]
            good = all(any(y[h:h + run]) for h in range(i + 1))
            if good:
                require(f > 0 and abs(g - f) <= step * f, "step bound")
            else:
                require(g == 0, "surviving empty run")
            updated[y] = g
        current = updated
    print(f"Checked signed moments and 3 overlapping corrections on {len(current)} states.")


if __name__ == "__main__":
    grid_checks()
    determinant_checks()
    interpolation_checks()
    correction_checks()
