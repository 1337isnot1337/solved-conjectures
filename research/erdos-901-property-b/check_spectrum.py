"""Finite numerical checks of the formulas in SPECTRUM.md, standard library only."""

from itertools import combinations, product
from math import asin, erfc, exp, isclose, log, pi, sqrt


def close(x, y):
    assert isclose(x, y, rel_tol=2e-8, abs_tol=2e-8), (x, y)


def cdf(x):
    return erfc(-x / sqrt(2)) / 2


def comparison():
    # In (4) the normal after completing squares has mean v, variance tau^2.
    # The two multiplier regions have values exp(t(1-p)) and 2 exp(-tp).
    count = 0
    for d in (0.0, 0.5):
        mu = sqrt(2 / pi) * exp(-d * d / 2)
        p = 2 * cdf(d) - 1
        for u, a, t in product(
            [i / 8 for i in range(-160, 161)],
            (0, 1e-5, 0.01, 0.3, 1),
            (-0.1, -0.001, 0, 0.001, 0.1),
        ):
            v, tau = u / (1 + a), 1 / sqrt(1 + a)
            mid = cdf((d - v) / tau) - cdf((-d - v) / tau)
            if v < 0:  # avoid subtracting two values very close to one
                mid = cdf((d + v) / tau) - cdf((v - d) / tau)
            high = cdf((v - d) / tau)
            mass = mid * exp(t * (1 - p)) + 2 * high * exp(-t * p)
            ratio = log(mass) - mu * v + a * mu * mu / (2 * (1 + a))
            # This grid does not assert a value for the proof constant.
            assert ratio <= 4 * (a + t * t) + 1e-12, (d, u, a, t, ratio)
            if a == t == 0:
                close(ratio, log(cdf(u + d) + cdf(u - d)) - mu * u)
            count += 1
    return count


def orthants():
    # C has off-diagonal entry z, so the correlation in the law is -z.
    for j in range(-50, 51):
        z = j / 100
        actual = 1 + (2 / pi) * asin(-z)  # four times the probability
        shifted = exp(-2 * z / pi)
        diagonal = z * z / (1 - z * z)
        assert 0 <= diagonal <= 1
        assert 2 * diagonal <= 4 * z * z
        assert actual <= shifted * exp(8 * diagonal) + 1e-13
    return 101


def spectral():
    # Uniform k-subsets have one positive eigenvalue, with eigenvector 1.
    count = 0
    for n in range(2, 12):
        for k in range(2, n + 1):
            edges = list(combinations(range(n), k))
            d = [[0.0] * n for _ in range(n)]
            b = [0.0] * n
            for e in edges:
                for i in e:
                    b[i] += 1 / len(edges)
                    for j in e:
                        if i != j:
                            d[i][j] += 1 / len(edges)
            positive = k * (k - 1) / n
            for i in range(n):
                close(sum(d[i]), positive)
                for j in range(n):
                    if i != j:
                        close(d[i][j], positive / (n - 1))
            # J is twice the all-ones projection minus identity.
            close(sum(sum(row) for row in d) * 2 / n, 2 * positive)
            assert sum(x * x for x in b) <= 1 + positive + 1e-10
            for coeff in ([1] * n, [(-1) ** i for i in range(n)], list(range(n))):
                norm2 = sum(x * x for x in coeff)
                mean = sum(sum(coeff[i] for i in e) ** 2 for e in edges)
                mean /= len(edges) * norm2
                diff = mean - sum(x * x * y for x, y in zip(coeff, b)) / norm2
                trace = sum(
                    coeff[i] * coeff[j] * d[i][j] / norm2
                    for i in range(n) for j in range(n)
                )
                close(diff, trace)
                assert abs(trace) <= positive + 1e-10
                count += 1
    return count


def derivatives():
    # Different widths, signs, means and pair parameters in the same objective.
    n = 5
    rows = [
        (e, (-1) ** (sum(e) + len(e)))
        for k in range(1, n + 1) for e in combinations(range(n), k)
    ]
    normalizer = sum(2.0 ** -len(e) for e, _ in rows)
    q = [2.0 ** -len(e) / normalizer for e, _ in rows]

    def objective(t):
        values, slopes = [], []
        mu = sqrt(2 / pi)
        for e, sign in rows:
            value = -mu * sign * sum((i - 1 + (i - 3) * t) / 20 for i in e)
            slope = -mu * sign * sum((i - 3) / 20 for i in e)
            for i, j in combinations(e, 2):
                v = (i + j - 3) / 100
                z = ((i - j) / 100) + v * t
                value += mu * mu * z - 4 * z * z
                slope += (mu * mu - 8 * z) * v
            values.append(value)
            slopes.append(slope)
        zsum = sum(w * exp(-h) for w, h in zip(q, values))
        law = [w * exp(-h) / zsum for w, h in zip(q, values)]
        entropy = sum(w * log(w / v) for w, v in zip(law, q))
        close(entropy + sum(w * x for w, x in zip(law, values)), -log(zsum))
        return -log(zsum), sum(w * x for w, x in zip(law, slopes))

    for i in range(-10, 11):
        t = i / 10
        val, slope = objective(t)
        eps = 1e-5
        close((objective(t + eps)[0] - objective(t - eps)[0]) / (2 * eps), slope)
        assert objective(0)[0] <= val - t * slope + 1e-10
    return 21


if __name__ == "__main__":
    print("one-dimensional comparisons", comparison())
    print("bivariate orthants", orthants())
    print("projection tests", spectral())
    print("Gibbs derivative tests", derivatives())
