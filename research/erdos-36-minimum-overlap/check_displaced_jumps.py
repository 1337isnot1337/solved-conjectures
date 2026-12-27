"""Exact checks for displaced-jumps.md. Python 3.12 with the standard library."""

import sys
from fractions import Fraction
from itertools import accumulate
from math import gcd
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_run_propagation import counts, exchange, pairs, require, slopes, solve, words


def conv(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    result[i + j] += x * y
    return result


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def corr(x, k):
    return sum(x[i] * x[i + k] for i in pairs(len(x), k))


def jumps(a):
    return [0] + [x - y for x, y in zip(a[1:], a[:-1], strict=True)] + [0]


def contact_data(a):
    c = counts(a)
    peak = max(c.values())
    contacts = [k for k, h in c.items() if h == peak]
    jump = jumps(a)
    t = {k: corr(jump, k) for k in contacts}
    return c, peak, contacts, jump, t


def jump_profiles(a, den, beta, skew):
    size = len(a)
    alpha = beta**3
    jump = jumps(a)
    p = [den + 1, -2, 1]
    powers = [[1]]
    for _ in range(size - 2):
        powers.append(conv(powers[-1], p))
    core = conv([1, -2, 1], [beta - skew, alpha, beta + skew])
    core[2] += den
    dy = [0] * (2 * size + 1)
    total = den ** (size - 1)
    for c in range(1, size):
        if not jump[c]:
            continue
        weights = conv(conv(powers[size - 1 - c], powers[c - 1][::-1]), core)
        require(
            len(weights) == 2 * size + 1 and sum(weights) == total, ("normalization", c)
        )
        require(dot(weights, range(len(weights))) == 2 * c * total, ("centering", c))
        for i, w in enumerate(weights):
            dy[i] += jump[c] * w
    red = [a[0] * total + x for x in accumulate(dy)]
    require(red.pop() == a[-1] * total, ("right exterior", a))
    return red, total


def odd_defect(a, f):
    return sum((1 - 2 * x) * (f[2 * i + 1] - f[2 * i]) for i, x in enumerate(a))


def profile(a, den, beta, adjust):
    f, total = jump_profiles(a, den, beta, 0)
    if adjust:
        g, _ = jump_profiles(a, den, beta, 1)
        u = odd_defect(a, f)
        v = odd_defect(a, g) - u
        skew = Fraction(-u, v)
        require(abs(skew) < beta / 2, ("skew", a, skew))
        f = [
            x * skew.denominator + (y - x) * skew.numerator
            for x, y in zip(f, g, strict=True)
        ]
        total *= skew.denominator
        require(odd_defect(a, f) == 0, ("odd", a))
    else:
        skew = Fraction(0)
    common = gcd(total, *f)
    f = [x // common for x in f]
    total //= common
    require(
        min(f) >= 0 and max(f) <= total and sum(f) == len(a) * total,
        ("box or balance", a),
    )
    return f, total, skew


def heights(f, den):
    blue = [den - x for x in f]
    return conv(f[::-1], blue)


def certificate(word, bits, beta, kind):
    a = list(map(int, word))
    size = len(a)
    _, peak, contacts, jump, t = contact_data(a)
    require(2 * sum(a) == size and a[0] and max(t.values()) <= 0, ("hypotheses", word))
    covered = {
        p
        for k in contacts
        for i in pairs(size, k)
        if a[i] and not a[i + k]
        for p in (i, i + k)
    }
    require(len(covered) == size, ("coverage", word))
    if kind == "full":
        require(
            a[-1] == 0
            and all(
                not (k > 0 and t[k] == 0 and jump[k] and jump[k] + jump[size - k] == 0)
                for k in contacts
            ),
            ("cancellation", word),
        )
    f, total, h = profile(a, 2**bits, beta, kind == "full")
    scores = heights(f, total)
    top = max(scores)
    gap = Fraction(2 * peak * total**2 - top, 2 * total**2)
    require(gap > 0, ("peak", word))
    power = gap.denominator.bit_length() - gap.numerator.bit_length()
    print(
        "board",
        size,
        "peak",
        peak,
        "contacts",
        contacts,
        "covered",
        len(covered),
        "largest lag",
        scores.index(top) + 1 - 2 * size,
        "power",
        power,
        "skew floor",
        h // 1,
    )
    if kind == "free":
        return
    if kind == "mirror":
        require(a == a[::-1], ("mirror", word))
    v = [exchange(a, s) for s in range(1, size)]
    odd = [
        [
            (a[i + s] - x if i + s < size else 0) - (a[i - s] - x if i >= s else 0)
            for i, x in enumerate(a)
        ]
        for s in range(1, size)
    ]
    ranks = tuple(solve(cols, [0] * size)[1] for cols in (v, odd))
    require(
        ranks
        == ((size - 1, size - 1) if kind == "full" else (size // 2 - 1, size // 2)),
        ("rank", ranks),
    )
    twice = [x for x in a for _ in range(2)]
    columns = [exchange(twice, s) for s in range(1, 2 * size)]
    target = [x - total * y for x, y in zip(f, twice, strict=True)]
    coeff, _ = solve(columns, target)
    weights = [Fraction(1, size) - x / total for x in coeff]
    require(min(weights) > 0, ("weight", word))
    require(
        all(
            (x + dot(weights, row)) * total == total - y
            for x, row, y in zip(twice, zip(*columns, strict=True), f, strict=True)
        ),
        ("complement", word),
    )
    require(2 * size * min(weights) > 1, ("reserve", word))
    print("ranks", ranks)


def small_boards():
    cases = 0
    admissible = 0
    aligned = 0
    adjusted = 0
    den = 2**36
    beta = 64
    for size in range(2, 13, 2):
        # Compare the full jump identity including zero lag and the two outside cuts.
        scale = den ** (size - 1)
        p = [den + 1, -2, 1]
        powers = [[1]]
        for _ in range(2 * size):
            powers.append(conv(powers[-1], p))
        core = conv([1, -2, 1], [beta, beta**3, beta])
        core[2] += den
        double = conv(core, core[::-1])
        fs = {
            c: conv(core, conv(powers[size - 1 - c], powers[c - 1][::-1]))
            for c in range(1, size)
        }
        ts = {
            k: conv(double, conv(powers[size - 2 - k], powers[size - 2 + k][::-1]))
            for k in range(2 - size, size - 1)
        }
        for mid in words(size - 1, size // 2 - 1):
            a = [1] + mid
            cases += 1
            c, m, contacts, j, t = contact_data(a)
            unit = exchange(a, 1)
            for k in contacts:
                loss = 2 * m - c[k - 1] - c[k + 1]
                require(t[k] - loss == slopes(a, unit, k), ("unit", a, k))
                aligned += 1
            f, total = jump_profiles(a, den, beta, 0)
            require(
                total == scale
                and sum(f) == size * total
                and min(f) >= 0
                and max(f) <= total,
                ("direct box", a),
            )
            scores = [0, 0] + heights(f, total) + [0, 0]
            diff = [
                scores[i] + scores[i + 2] - 2 * scores[i + 1]
                for i in range(4 * size + 1)
            ]
            rhs = [0] * len(diff)
            for k, pair in ts.items():
                weight = corr(j, k)
                for i, b in enumerate(pair):
                    rhs[i] += weight * b
            for i, displacement in fs.items():
                for x, y in enumerate(displacement):
                    rhs[2 * size + x] += scale * j[i] * y
                    rhs[x] -= a[-1] * scale * j[i] * y
                    rhs[4 * size - x] += (1 - a[-1]) * scale * j[i] * y
            rhs[-1] += (1 - a[-1]) * scale**2
            require(diff == rhs, ("full identity", a))
            if max(t.values()) > 0:
                continue
            admissible += 1
            require(max(scores) < 2 * m * total**2, ("symmetric move", a))
            if a[-1] == 0 and all(
                not (k > 0 and t[k] == 0 and j[k] and j[k] + j[size - k] == 0)
                for k in contacts
            ):
                g, d, _ = profile(a, den, beta, True)
                require(max(heights(g, d)) < 2 * m * d * d, ("adjusted", a))
                adjusted += 1
    print(
        "boards, contacts, eligible, adjusted tests",
        cases,
        aligned,
        admissible,
        adjusted,
    )


def examples():
    certificate("110011111100000000111010", 56, 128, "full")
    certificate("110001000100010111111010", 56, 128, "full")
    certificate(
        "1111110000001111000000000000000011110111111111111110000010", 56, 128, "full"
    )
    certificate("1110111000001001000001110111", 56, 128, "mirror")
    certificate("111000111110100000000111", 56, 128, "free")


def limits():
    for word, adjust, k in (("111110010000", True, 12), ("111100110000", False, 7)):
        a = list(map(int, word))
        _, m, contacts, _, t = contact_data(a)
        require(max(slopes(a, exchange(a, 1), i) for i in contacts) == 0, "weak unit")
        require((max(t.values()) == 0) == adjust, "exception sign")
        f, d, _ = profile(a, 2**36, 64, adjust)
        vals = heights(f, d)
        require(vals[len(f) - 1 + k] > 2 * m * d * d, ("rise", word))
        print("rise at fine lag", word, k)


if __name__ == "__main__":
    small_boards()
    examples()
    limits()
