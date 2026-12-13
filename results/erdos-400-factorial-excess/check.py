"""Small exact checks of the arithmetic and probabilistic steps in the proof."""

from fractions import Fraction
from math import ceil, factorial
from statistics import mean


def valuation(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def check_carries():
    tested = 0
    for h in range(1, 8):
        for t in range(h + 1, 61):
            for a in range(1, (t - 1) // h + 1):
                b = t - h * a
                ratio = factorial(t) // (factorial(a) ** h * factorial(b))
                for p in [2, 3, 5, 7, 11]:
                    power, total = p, 0
                    while power <= t:
                        total += (h * (a % power) - (t % power) + power - 1) // power
                        power *= p
                    assert total == valuation(ratio, p)
                    tested += 1
    print(tested, "multinomial valuations compared by exact division")


def check_interval():
    tested = 0
    for p in (2, 3, 5, 7):
        for h in (1, 2, 5):
            for a in (32, 81, 125):
                for t in range(2, 30):
                    for j in range(1, 6):
                        power = p**j
                        if power <= 9:
                            continue
                        for s in (0, 1, power // 2, power - 1):
                            u = 9
                            r = power if a % power == 0 else t * a % power
                            bound = max(0, (h * (r - u) - s + power - 1) // power)
                            for x in range(t * a - u, t * a):
                                # Compute b from the target residue rather than rounding a score.
                                actual = (h * (x % power) + ((s - h * x) % power) - s) // power
                                assert bound <= actual
                                tested += 1
    print(tested, "child positions checked, including wraparound")


def check_moments():
    tested = 0
    for p in (2, 3, 5):
        for h in (1, 2, 4, 7):
            thresholds = [Fraction(t, 6) for t in (5, 1, 3, 0)]
            # Every jump in z is at a multiple of the mesh, so midpoints integrate exactly.
            mesh = 6 * h * p**3
            scores = [0] * mesh
            independent_variance = 0
            for j, s in enumerate(thresholds):
                digits = [ceil(h * (Fraction((2*i + 1) * p**j, 2*mesh) % 1) - s)
                          for i in range(mesh)]
                mu = Fraction(h + 1, 2) - s
                assert Fraction(sum(digits), mesh) == mu
                v = Fraction(h*h - 1, 12) + s * (1 - s)
                assert mean((x - mu)**2 for x in digits) == v
                independent_variance += v
                scores = [x + y for x, y in zip(scores, digits)]
            mu = Fraction(sum(scores), mesh)
            centered = [x - mu for x in scores]
            assert mean(x*x for x in centered) >= independent_variance
            signs = [(x > 0) - (x < 0) for x in centered]
            bias = Fraction(sum(signs), mesh)
            tilted = [1 + (z - bias) / 2 for z in signs]
            assert min(tilted) >= 0 and max(tilted) <= 2 and mean(tilted) == 1
            gain = mean(w*x for w, x in zip(tilted, centered))
            assert gain == mean(abs(x) for x in centered) / 2 > 0
            tested += 1
    print(tested, "exact joint integrations and changes of law checked")


def check_demand():
    def digit_sum(u, p):
        total = 0
        while u:
            u, r = divmod(u, p)
            total += r
        return total

    tested = 0
    for n in range(3, 51):
        for m in range(1, 9):
            for h in range(1, 7):
                for a in range(1, (n + m - 1) // h + 1):
                    b = n + m - h * a
                    product = factorial(a)**h * factorial(b)
                    for p in (2, 3, 5, 7):
                        gap = h * digit_sum(a, p) + digit_sum(b, p) - digit_sum(n, p) - m
                        actual = valuation(factorial(n), p) - valuation(product, p)
                        assert gap == (p - 1) * actual
                        tested += 1
    print(tested, "signed digit budgets checked against factorial valuations")


def check_extra_carries():
    tested = 0
    for p in (11, 13, 17, 19, 23, 31):
        for e in (1, 2, 3):
            for m in range(1, 10):
                for i in range(m):
                    t = 100 * p**e + i
                    for h in (2, 3, 4, 7):
                        for a in (p**e - 1, p**e + p - 1, 2 * p**e - p - 1):
                            b = t - h * a
                            assert b > 0
                            for j in range(1, e + 2):
                                power = p**j
                                if power < 10 * m or a % power <= i:
                                    continue
                                base = int(j <= e)
                                high = int(10 * (a % power) >= 9 * power)
                                units = t // power - h * (a // power) - b // power
                                assert 4 * units >= 4 * base + h * high
                                tested += 1
    print(tested, "levels checked near a high prime power")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    check_carries()
    check_interval()
    check_moments()
    check_demand()
    check_extra_carries()
