"""Integer checks of the variance proof and its quadratic examples."""

from collections import Counter
from fractions import Fraction
from itertools import product


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def pentagon(values):
    v = [values[i] * values[(i + 2) % 5] for i in range(5)]
    a, b, c, d, e = values
    total = sum(v[i] * v[i - 1] for i in range(5)) + a * b * c * d * e
    square_sum = sum(t * t for t in v)
    require(total >= 0 or 4 * total**2 <= 3 * square_sum**2, values)


def moments(n, m, hist):
    require(sum(hist.values()) == n, "shift count")
    require(sum(k * w for k, w in hist.items()) == m**2, "pair count")
    return tuple(
        Fraction(n ** (i - 1) * sum(k**i * w for k, w in hist.items()), m ** (2 * i)) - 1
        for i in (2, 3)
    )


def cyclic(n, subset):
    m = len(subset)
    group = range(n)
    r = [sum((t + i) % n in subset for t in subset) for i in group]
    x, d = moments(n, m, Counter(r))
    g = [n * t - m**2 for t in r]
    z = Fraction(sum(g[i] * g[j] * g[(i + j) % n] for i in group for j in group),
                 n**2 * m**6)
    count = {(i, j, k): sum(all((s + t) % n in subset for s in (i, j, k))
                             for t in group)
             for i, j, k in product(group, repeat=3)}
    pair = cubic = other = quartic = original = 0
    for a, b, c, e in product(group, repeat=4):
        rows = (0, a, b, c, e, 0, a)
        h = [count[rows[i:i + 3]] for i in range(5)]
        original += h[0] * h[1] * h[2] * h[3] * h[4]
        u, v, w, t, _ = [n**2 * value - m**3 for value in h]
        pair += u * v
        cubic += u * v * w
        other += u * v * t
        quartic += u**2 * w**2
    normalize = lambda a, j: Fraction(a, n**4 * m**(3 * j))
    require(normalize(pair, 2) == x, "quadratic")
    require(normalize(cubic, 3) >= x**2, "consecutive")
    require(normalize(other, 3) >= 2 * z, "nonconsecutive")
    require(normalize(quartic, 4) == d**2, "squared product")
    lhs = Fraction(n**6 * original, m**15)
    error = 1 + 5 * (x + x**2 + 2 * z) - lhs
    require(error <= 0 or 4 * error**2 <= 75 * d**4, "full bound")
    return 3 * d**4 <= 4 * (x + x**2 + 2 * z)**2


def shells(q, direct=False):
    squares = {i * i % q for i in range(1, q)}
    u = next(i for i in range(1, q) if i not in squares)
    levels = {u * i * i % q: int(i == 4) for i in range(1, 5)}
    require(len(levels) == 4 and not squares.intersection(levels), "levels")
    m, n = 4 * q * (q - 1), 2 * q**3
    hist = Counter({m: 1, 0: 1})
    for t in range(q):
        sign = 0 if not t else 1 if t in squares else -1
        multiplicity = q * (q + sign) - int(t == 0)
        by_parity = [0, 0]
        for a, i in levels.items():
            for b, j in levels.items():
                if t == 0:
                    value = q if a != b else 0
                elif (4 * a * t - (b - a - t)**2) % q == 0:
                    value = q + (q - 1) * sign
                else:
                    value = q - sign
                by_parity[i ^ j] += value
        for value in by_parity:
            hist[value] += multiplicity

    if direct:
        subset = []
        for a, b, c in product(range(q), repeat=3):
            t = (a * b + c * c) % q
            if t in levels:
                subset.append((levels[t], a, b, c))
        pairs = Counter((i ^ j, (a - d) % q, (b - e) % q, (c - f) % q)
                        for i, a, b, c in subset for j, d, e, f in subset)
        actual = Counter(pairs.values())
        actual[0] += n - len(pairs)
        require(hist == actual, "direct shell histogram")
    x, d = moments(n, m, hist)
    return 3 * d**4 <= 4 * x**2


def main():
    for v in product((-1, 0, 1, 2, 9), repeat=5):
        pentagon(v)
    print("Checked 3125 pointwise inequalities.")
    tested = certified = 0
    for n in range(1, 7):
        for mask in range(1, 1 << n):
            a = {i for i in range(n) if mask >> i & 1}
            certified += cyclic(n, a)
            tested += 1
    print(f"Checked {tested} cyclic sets. The criterion certified {certified}.")
    for q in (11, 13):
        shells(q, direct=True)
    for q in (1009, 2003, 4001):
        require(shells(q), f"large shell test at {q}")
    print("Checked direct histograms at 11 and 13 and moment tests at 1009, 2003 and 4001.")


if __name__ == "__main__":
    main()
