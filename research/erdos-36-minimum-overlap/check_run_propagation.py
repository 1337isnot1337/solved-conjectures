"""Exact checks for run-propagation.md. Python 3.12, standard library only."""

from fractions import Fraction
from itertools import combinations


def require(ok, context):
    if not ok:
        raise ArithmeticError(context)


def words(size, mass):
    for support in combinations(range(size), mass):
        a = [0] * size
        for i in support:
            a[i] = 1
        yield a


def pairs(size, k):
    return range(max(0, -k), min(size, size - k))


def slopes(a, v, k):
    return sum(v[i] * (1 - a[i + k]) - a[i] * v[i + k] for i in pairs(len(a), k))


def counts(a):
    size = len(a)
    return {
        k: sum(a[i] * (1 - a[i + k]) for i in pairs(size, k))
        for k in range(-size, size + 1)
    }


def exchange(a, s):
    return [
        sum(a[j] - x for j in (i - s, i + s) if 0 <= j < len(a))
        for i, x in enumerate(a)
    ]


def add(x, y, scale=1):
    return [scale * u + v for u, v in zip(x, y, strict=True)]


def transport(a, x):
    left = [x[0]] + x[:-1]
    right = x[1:] + [x[-1]]
    return add(exchange(a, 1), add(left, right), -x[0] - x[-1])


def odd(a):
    return [a[i ^ 1] - x for i, x in enumerate(a)]


def check_identity(a, c, k, x):
    sign = 1 if k > 0 else -1
    other_end = x[-1] if k > 0 else x[0]
    curvature = c[-k - 1] + c[-k + 1] - 2 * c[-k]
    neighbors = slopes(a, x, k - sign) + slopes(a, x, k + sign)
    require(
        slopes(a, transport(a, x), k) == neighbors - other_end * curvature,
        ("boundary", a, k, x),
    )


def small_boards():
    tests = 0
    for size in range(4, 15, 2):
        for middle in words(size - 2, size // 2 - 2):
            a = [1, *middle, 1]
            c = counts(a)
            peak = max(c.values())
            for k in range(1 - size, size):
                if c[k - 1] == c[k] == c[k + 1] == peak:
                    for i in range(size):
                        x = [0] * size
                        x[i] = 1
                        check_identity(a, c, k, x)
                        tests += 1
    print("interior basis tests", tests)


def check_parity(a):
    n = len(a) // 2
    c = counts(a)
    peak = max(c.values())
    jumps = [0] + [a[i] - a[i - 1] for i in range(1, 2 * n)]
    o = odd(a)
    contacts = 0
    for j in range(2 * n):
        require((c[j + 1] - c[j] - a[j] - a[n - 1 - j // 2]) % 2 == 0, ("parity", a, j))
        if c[j] != peak:
            continue
        contacts += 1
        loss = 2 * peak - c[j - 1] - c[j + 1]
        if j % 2:
            expected = -loss
            if not loss:
                require(jumps[j] == 0, ("odd turn", a, j))
        else:
            expected = 2 * sum(jumps[i] * jumps[i + j] for i in range(1, 2 * n - j, 2))
            if not loss:
                require(jumps[n - j // 2] == -jumps[j], ("even turn", a, j))
        require(slopes(a, o, j) == expected, ("odd slope", a, j))
    return contacts


def solve(columns, target):
    rows = [list(map(Fraction, row)) for row in zip(*columns, target, strict=True)]
    pivots = []
    for i in range(len(columns)):
        r = len(pivots)
        p = next((j for j in range(r, len(rows)) if rows[j][i]), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        rows[r] = [t / rows[r][i] for t in rows[r]]
        for j, row in enumerate(rows):
            if j != r and row[i]:
                rows[j] = add(rows[r], row, -row[i])
        pivots.append(i)
    coeffs = [Fraction(0)] * len(columns)
    for i, row in zip(pivots, rows):
        coeffs[i] = row[-1]
    expected = [
        sum(z * t for z, t in zip(coeffs, row, strict=True))
        for row in zip(*columns, strict=True)
    ]
    require(expected == target, ("span", target))
    return coeffs, len(pivots)


def example(word, multiplier, rounds, denominator, expected):
    a = list(map(int, word))
    size = len(a)
    n = size // 2
    require(sum(a) == n and a[0] == a[-1] == 1, word)
    c = counts(a)
    peak = max(c.values())
    contacts = [k for k in c if c[k] == peak]
    covered = {
        j
        for k in contacts
        for i in pairs(size, k)
        if a[i] and not a[i + k]
        for j in (i, i + k)
    }
    require(len(covered) == size, ("coverage", word))
    cols = [exchange(a, s) for s in range(1, size)]
    x = cols[0]
    if multiplier:
        require(a == a[::-1], word)
        check_parity(a)
        o = odd(a)
        x = add(x, [multiplier * y for y in o], 2)
        if size == 60:
            require(
                [(slopes(a, cols[0], j), slopes(a, o, j)) for j in [6, 10]]
                == [(1, -2), (-1, 2)],
                "forced ratio",
            )
            require(sum(x[i] * x[i + 9] for i in pairs(size, 9)) == -1, "square")
    print("size, peak, contacts", size, peak, contacts)
    for stage in range(rounds + 1):
        require(sum(x) == 0, "mass")
        require(
            all(
                (1 - 2 * t) * z >= int(v != 0)
                for t, z, v in zip(a, x, cols[0], strict=True)
            ),
            "sign",
        )
        zero = []
        for k in contacts:
            slope = slopes(a, x, k)
            require(slope <= 0, (word, stage, k))
            if not slope:
                zero.append(k)
                require(c[k - 1] == c[k + 1] == peak, ("exit", k))
                require(c[-k - 1] + c[-k + 1] <= 2 * c[-k], ("curvature", k))
                check_identity(a, c, k, x)
        print("stage, zero slopes", stage, zero)
        if stage < rounds:
            require(zero, "redundant round")
            x = add(x, transport(a, x), 8)
        else:
            require(not zero, "unfinished")
    if multiplier:
        cyclic = [add(cols[i - 1], cols[-i]) for i in range(1, n)]
        coeff, rank = solve(cyclic, x)
        coeff = coeff + [Fraction(0)] + coeff[::-1]
    else:
        coeff, rank = solve(cols, x)
    weights = [Fraction(1, n) - u / denominator for u in coeff]
    require(min(weights) >= 0, "negative weight")
    final = a
    for w, col in zip(weights, cols, strict=True):
        final = add(col, final, w)
    y = [denominator * (1 - t) - z for t, z in zip(a, x, strict=True)]
    require([t * denominator for t in final] == y, "complement")
    require(
        0 <= min(y) and max(y) <= denominator and sum(y) == n * denominator,
        "final box and mass",
    )
    score = {k: sum(y[i] * (denominator - y[i + k]) for i in pairs(size, k)) for k in c}
    best = max(score.values())
    require(best == expected < peak * denominator**2, "actual peak")
    print(
        "rank, peak numerator, denominator, lags",
        rank,
        best,
        denominator**2,
        [k for k in score if score[k] == best],
    )


def cyclic_example():
    a = list(map(int, "101111001111100000000110011000000001111100111101"))
    c = counts(a)
    peak = max(c.values())
    K = [k for k in c if k > 0 and c[k] == peak]
    require(
        a == a[::-1] and sum(a) == 24 and K == list(range(2, 9)) and peak == 11, "48"
    )
    require(
        len(
            {
                j
                for k in c
                if c[k] == peak
                for i in pairs(48, k)
                if a[i] and not a[i + k]
                for j in (i, i + k)
            }
        )
        == 48,
        "coverage",
    )
    check_parity(a)
    require(
        [(slopes(a, exchange(a, 1), k), slopes(a, odd(a), k)) for k in [4, 6]]
        == [(0, 4), (1, -2)],
        "incompatible weights",
    )
    u = [add(exchange(a, s), exchange(a, 48 - s)) for s in range(1, 5)]
    d = add(u[0], u[2], 2)
    require([slopes(a, d, k) for k in K] == [-27, -21, -8, 0, 0, -4, -8], "weak cyclic")
    x = add(d, transport(a, d), 8)
    v = [
        sum(w * y for w, y in zip([14, 3, 8, 1], row, strict=True))
        for row in zip(*u, strict=True)
    ]
    require(x == v and all(slopes(a, x, k) < 0 for k in K), "cyclic identity")
    y = add(a, x, 64)
    require(min(y) >= 0 and max(y) <= 64 and sum(y) == 24 * 64, "cyclic box")
    require(
        max(sum(y[i] * (64 - y[i + k]) for i in pairs(48, k)) for k in c)
        == 42998
        < peak * 64**2,
        "cyclic peak",
    )


def adverse():
    a = list(map(int, "100011111010010001"))
    x = exchange(a, 1)
    c = counts(a)
    require(max(c.values()) == c[6] == c[7] == c[8], "triple")
    require(
        max(slopes(a, x, k) for k in c if c[k] == max(c.values())) == 0,
        "weak first move",
    )
    require(all(not slopes(a, x, k) for k in (6, 7, 8)), "zero triple")
    check_identity(a, c, 7, x)
    require(slopes(a, transport(a, x), 7) == 1, "wrong sign without curvature")


if __name__ == "__main__":
    small_boards()
    print(
        "positive palindrome contacts",
        sum(
            check_parity(h + h[::-1])
            for n in range(2, 15, 2)
            for h in words(n, n // 2)
            if h[0]
        ),
    )
    example(
        "111111000010010001010001100111111001100010100010010000111111",
        1,
        3,
        65536,
        60128444990,
    )
    example(
        "1111111100000010100000111001110000010100000011111111", -1, 2, 8192, 805284842
    )
    example("1011011100000001101101", 0, 1, 128, 81721)
    cyclic_example()
    adverse()
    print("all checks passed")
