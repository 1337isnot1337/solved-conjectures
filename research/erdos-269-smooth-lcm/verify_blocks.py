"""Exact certificates for finite blocks in the repeated running-LCM series."""

from fractions import Fraction

PRIMES = (2, 3, 5)
SHIFT = (65, 41, 28)
SCALE = 10**40


def log_floor(p):
    """Compute floor(SCALE * log(p)) using the rational atanh series."""
    x = Fraction(p - 1, p + 1)
    total = Fraction(0)
    term = 2 * x
    for j in range(160):
        total += term / (2 * j + 1)
        term *= x * x
    upper = total + term / (321 * (1 - x * x))
    lo = int(SCALE * total)
    if int(SCALE * upper) != lo:
        raise ArithmeticError("logarithm enclosure too wide")
    return lo


LOGS = tuple(map(log_floor, PRIMES))


def floor_sum(n, m, a, b):
    """Sum floor((a*i+b)/m) over 0 <= i < n by Euclidean reciprocity."""
    total = 0
    while True:
        q, a = divmod(a, m)
        total += q * (n * (n - 1) // 2)
        q, b = divmod(b, m)
        total += q * n
        n, b = divmod(a * n + b, m)
        if not n:
            return total
        m, a = a, m


def removed(i, r):
    """Count products of powers of the other primes strictly below p_i**r."""
    a, b, c = (LOGS[(i + k) % 3] for k in range(3))
    last = r * a // (b + 1)
    if last != r * (a + 1) // b:
        raise ArithmeticError("uncertain row count")
    n = last + 1
    low = floor_sum(n, c + 1, -b - 1, r * a)
    high = floor_sum(n, c, -b, r * (a + 1))
    if low != high:
        raise ArithmeticError("uncertain floor sum")
    return n + low


def first(n):
    """First exponents of the three labels starting at the jump 2**n."""
    a, b, c = LOGS
    j, k = n * a // (b + 1), n * a // (c + 1)
    if (j, k) != (n * (a + 1) // b, n * (a + 1) // c):
        raise ArithmeticError("uncertain initial exponents")
    return n, j + 1, k + 1


def labels(exponents, length):
    indices = list(exponents)
    word = []
    for _ in range(length):
        left = [a * b for a, b in zip(indices, LOGS)]
        i = left.index(min(left))
        if any(left[i] + indices[i] >= left[j] for j in range(3) if i != j):
            raise ArithmeticError("uncertain jump order")
        word.append(i)
        indices[i] += 1
    return tuple(word)


def column(indices, word):
    """Compute C_i(r + SHIFT[i]) - C_i(r) for every event of a block."""
    rows = []
    for i, (r, shift) in enumerate(zip(indices, SHIFT)):
        prefix = [0]
        for h in range(1, word.count(i) + shift):
            prefix.append(prefix[-1] + removed(i, r + h))
        rows.append(iter([prefix[k + shift] - prefix[k] for k in range(word.count(i))]))
    return tuple(next(rows[i]) for i in word)


CERTIFICATE = [
    (505, 380), (570, 462), (2063, 21), (2128, -3),
    (2193, -109), (3621, 202), (3686, 190), (3751, 223),
    (5309, -210), (7631, -81), (9189, -152), (9254, 226),
    (10747, -548), (10812, -615), (10877, -349), (12370, 50),
    (12435, 86), (13993, 27), (14757, 63), (16315, -232),
    (16380, -38), (17873, -9), (17938, -252), (19431, -112),
    (19496, -4), (21119, -36), (23376, 23), (23441, -398),
    (24934, 12), (24999, 63), (25064, 206), (26557, 187),
    (26622, 299), (28180, -112), (29803, 53), (30567, -139),
    (32060, -213), (32125, -89), (32190, -118), (33618, 136),
    (33683, -122), (33748, -194), (35306, 57), (39186, 29),
    (39251, 179), (40744, -245), (40809, 475), (40874, 358),
    (42367, 227), (42432, 307), (43990, -7), (46312, 282),
    (46377, 222), (47870, 59), (47935, -165), (48000, 13),
    (49428, 105), (49493, 316), (49558, -245), (51116, -50),
    (53438, -194), (54996, -202), (55061, -64), (56554, 228),
    (56619, 182), (56684, 93), (58177, -321), (58242, -107),
    (59800, 233), (60564, 97), (62122, 93), (62187, -220),
    (63680, 163), (63745, -49), (65303, -206), (65368, -186),
    (66926, -162), (69248, 1), (70806, 98), (70871, 44),
    (72364, 24), (72429, 52), (73987, -14), (74052, 188),
    (75610, -77), (76374, -121), (77867, 123), (77932, -134),
    (77997, -90), (79490, -14), (79555, -132), (81113, 226),
    (84993, -195), (85058, -80), (86551, 101), (86616, -159),
    (86681, 236), (88174, -416), (88239, -275), (89797, -102),
    (92119, -45), (92184, -85), (93677, 133), (93742, 161),
    (93807, 226), (95300, 201), (95365, 149), (96923, -89),
    (99245, -4),
]


def verify():
    length = 81
    word = labels(first(CERTIFICATE[0][0]), length)
    sums = [0] * length
    for n, weight in CERTIFICATE:
        a, b = first(n), first(n + SHIFT[0])
        if tuple(y - x for x, y in zip(a, b)) != SHIFT:
            raise ValueError("wrong exponent differences")
        if labels(a, length) != word or labels(b, length) != word:
            raise ValueError("different jump words")
        for i, x in enumerate(column(a, word)):
            sums[i] += x * weight
    if word[0] != 0 or sums != [-917] + [0] * (length - 1):
        raise ValueError("bad annihilation certificate")
    q = 1
    for i in word[1:]:
        q *= PRIMES[i]
    w = 2 * sum(abs(c) for _, c in CERTIFICATE)
    # Each step to the next jump takes at most log(2) in logarithmic time.
    x = max(n for n, _ in CERTIFICATE) + SHIFT[0] + length - 1
    bound = (x + 1)**3 + 120 * (x + 2)**2
    print("pairs, M0, future zeros:", len(CERTIFICATE), sums[0], len(sums) - 1)
    print("first exponents:", first(min(n for n, _ in CERTIFICATE)))
    print("W, X upper bound, Q:", w, x, q)
    print("excluded D through", (q - 1) // (w * bound))


if __name__ == "__main__":
    verify()
