"""Exact replay for geometric exchanges in the minimum-overlap problem."""

from fractions import Fraction
from itertools import combinations
from math import comb


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def correlation(a, b, k):
    return sum(a[i] * b[i + k] for i in range(max(0, -k), min(len(a), len(a) - k)))


def signed_counts(a):
    blue = [1 - x for x in a]
    return {k: correlation(a, blue, k) for k in range(-len(a), len(a) + 1)}


def circular_step(a, s):
    size = len(a)
    return [a[(i + s) % size] + a[(i - s) % size] - 2 * a[i] for i in range(size)]


def geometric_direction(a, q):
    steps = [circular_step(a, s) for s in range(1, len(a))]
    return [sum(q**i * v for i, v in enumerate(column)) for column in zip(*steps)]


def path_average(a, lam):
    # Thomas elimination for I minus lambda times the reflecting path Laplacian.
    diagonal = [1 + lam] + [1 + 2 * lam] * (len(a) - 2) + [1 + lam]
    rhs = list(a)
    for i in range(1, len(a)):
        factor = lam / diagonal[i - 1]
        diagonal[i] -= factor * lam
        rhs[i] += factor * rhs[i - 1]
    g = [0] * len(a)
    g[-1] = rhs[-1] / diagonal[-1]
    for i in reversed(range(len(a) - 1)):
        g[i] = (rhs[i] + lam * g[i + 1]) / diagonal[i]
    return g


def ordinary_bound(a, q, counts, alpha, beta):
    """Lower bounds for the drops of each active slope of the cyclic average."""
    size = len(a)
    m = max(counts.values())
    lam = q / (1 - q) ** 2
    delta = (1 - alpha - beta) / 2
    mean_step = 2 * q / (1 - q**2)
    seam = abs(alpha - beta) * (1 - q ** (size // 2)) / (1 + q ** (size // 2))
    theta = {k: (1 + (alpha - beta) * (1 if k > 0 else -1)) / 2 for k in counts}
    source = {j: (2 - theta[j]) * counts[j] + theta[j] * counts[-j] for j in counts}
    source[0] = lam
    lower = {}
    for k in counts:
        if counts[k] == m:
            average = sum(q ** abs(k - j) * value for j, value in source.items())
            lower[k] = (
                2 * m
                - (1 - q) / (1 + q) * average
                - theta[k] * (m - counts[-k])
                - mean_step * (abs(delta) + seam)
            )
    return lower


def path_identity(a, q):
    size = len(a)
    lam = q / (1 - q) ** 2
    g = path_average(a, lam)
    alpha, beta = g[0], g[-1]
    require(sum(g) == sum(a) and 0 < min(g) <= max(g) < 1, "path feasibility")
    for edge, opposite, letters in [(alpha, beta, a), (beta, alpha, a[::-1])]:
        moment = sum(x * q**i for i, x in enumerate(letters))
        require(edge == (1 - q) * moment + q**size * opposite, "endpoint moment")
    blue, other = [1 - x for x in a], [1 - x for x in g]
    counts = signed_counts(a)
    prefix, skew = [0], [0]
    for x, y in zip(a, a[::-1]):
        prefix.append(prefix[-1] + x + y - 1)
        skew.append(skew[-1] + x - y)
    delta = (1 - alpha - beta) / 2

    def theta(k):
        return (1 + (alpha - beta) * (1 if k > 0 else -1)) / 2

    potential, mixed = {}, {}
    for k in counts:
        mixed[k] = correlation(g, blue, k) + correlation(a, other, k)
        require(
            counts[k] - counts[-k] == (skew[k] if k >= 0 else -skew[-k]),
            "two signed counts",
        )
        potential[k] = (
            mixed[k] - theta(k) * (counts[k] - counts[-k]) + delta * prefix[abs(k)]
        )
    require(potential[-size] == potential[size] == 0, "lag boundary values")
    for k in range(1 - size, size):
        source = (
            lam
            if k == 0
            else (
                (2 - theta(k)) * counts[k]
                + theta(k) * counts[-k]
                + delta * prefix[abs(k)]
            )
        )
        actual = potential[k] + lam * (
            2 * potential[k] - potential[k - 1] - potential[k + 1]
        )
        require(actual == source, "lag recurrence")
    switches = sum(a[i-1] != a[i] for i in range(1, size))
    require(mixed[0] / 2 <= switches * q / (1 - q**2), "transition bound")
    maximum = max(counts.values())
    active = [k for k in counts if counts[k] == maximum]
    if delta == 0 and (lam <= 2 * maximum or mixed[0] <= 2 * maximum):
        require(
            all(mixed[k] < 2 * maximum for k in active if counts[-k] == maximum),
            "paired descent",
        )
    scale = (1 - q) * q / ((1 + q) * (1 - q**size))
    direction = [scale * v for v in geometric_direction(a, q)]
    correction = (alpha - beta) * q / ((1 + q) * (1 - q**size))
    for i, v in enumerate(direction):
        require(
            g[i] - a[i] - v == correction * (q**i - q ** (size - 1 - i)),
            "seam identity",
        )
    bound = ordinary_bound(a, q, counts, alpha, beta)
    for k in active:
        require(
            correlation(a, direction, k) - correlation(direction, blue, k) >= bound[k],
            "global comparison for cyclic exchanges",
        )
    return 2 * size - 1


def peak_example(word, amplitude, bound, knots):
    a = list(map(int, word))
    direction = geometric_direction(a, Fraction(1, 2))
    moved = [x + amplitude * v for x, v in zip(a, direction)]
    require(
        sum(moved) == len(a) // 2 and 0 <= min(moved) <= max(moved) <= 1, "finite move"
    )
    counts = signed_counts(moved)
    peak = max(counts.values())
    require(
        peak / (len(a) // 2) < bound
        and {k for k in counts if counts[k] == peak} == knots,
        "improved global peak",
    )
    return a


def examples():
    a = peak_example(
        "1001110000000010111110011111100111110100000000111001",
        Fraction(1, 8),
        Fraction(9, 20),
        {-6, 6},
    )
    cs = signed_counts(a)
    require(
        a == a[::-1]
        and [k for k in cs if k > 0 and cs[k] == 12] == [3, 4, 5, 6, 7, 8, 10, 12]
        and max(cs.values()) == 12,
        "paired contacts",
    )
    endpoints = set()
    for k in cs:
        if cs[k] == 12:
            for i in range(max(0, -k), min(len(a), len(a) - k)):
                if a[i] and not a[i + k]:
                    endpoints.update((i, i + k))
    require(len(endpoints) == len(a), "endpoint coverage")
    b = [1 - x for x in a]
    require(
        [-correlation(b, b, k) for k in [5, 6, 7]] == [-12, -12, -11], "upward bend"
    )

    def moment(q):
        return sum(q**i * (2 * x - 1) for i, x in enumerate(a))

    require(moment(Fraction(3, 4)) > 0 > moment(Fraction(4, 5)), "root bracket")
    # For each q in the closed bracket, lambda is at most 20, strictly below 24.
    require(Fraction(4, 5) / (1 - Fraction(4, 5)) ** 2 == 20, "smoothing scale")
    unpaired = list(map(int, "10000001011011101111111010000010"))
    q = Fraction(3, 4)
    g = path_average(unpaired, q / (1 - q) ** 2)
    mixed_counts = signed_counts(unpaired)
    bounds = ordinary_bound(unpaired, q, mixed_counts, g[0], g[-1])
    require(
        mixed_counts[1] == 7
        and mixed_counts[-1] == 6
        and 1 in bounds
        and all(k in bounds for k in range(5, 10)),
        "unpaired example",
    )
    require(min(bounds.values()) > Fraction(3, 10), "strict ordinary bound")
    path_identity(unpaired, q)
    a = peak_example(
        "0000100100111010111111110101100111000000",
        Fraction(2, 9),
        Fraction(79, 200),
        {5},
    )
    cs = signed_counts(a)
    require(cs[6] == max(cs.values()) == 8, "obstructing contact")
    b = [1 - x for x in a]
    coefficients = []
    for s in range(1, len(a)):
        v = circular_step(a, s)
        coefficients.append(correlation(v, b, 6) - correlation(a, v, 6))
    # Substitute q=x/(1+x), and multiply by (1+x)**degree.
    degree = len(coefficients) - 1
    transformed = [
        sum(coefficients[s] * comb(degree - s, i - s) for s in range(i + 1))
        for i in range(degree + 1)
    ]
    require(min(transformed) == 1 and transformed[-1] == 120, "polynomial positivity")


def main():
    words = rows = 0
    for size in range(2, 11, 2):
        for reds in combinations(range(size), size // 2):
            a = [int(i in reds) for i in range(size)]
            for q in [Fraction(1, 2), Fraction(4, 5)]:
                rows += path_identity(a, q)
            words += 1
    require(
        all(not (37900 * n < 100000 * p < 38093 * n)
            for n in range(1, 29) for p in range(n + 1)),
        "published bounds exclude denominators through 28",
    )
    examples()
    print(
        f"{words} balanced words, {rows} exact recurrence rows, three examples passed"
    )


if __name__ == "__main__":
    main()
