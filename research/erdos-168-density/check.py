"""Exact finite checks for the irrationality criterion in Erdős 168(ii)."""

from fractions import Fraction
from math import floor


def labels(i, j):
    c = (i - j) % 3
    if j == 0:
        return ()
    if j == 1:
        return ((c - 1) % 3,)
    if j == 3:
        return (c, (c - 1) % 3)
    return (c,)


def check_initial():
    board = sorted((2**i * 3**j, i, j) for i in range(5) for j in range(4)
                   if 2**i * 3**j <= 27)
    n, w, lengths = [0] * 3, [1, 0, 0], [0] * 4
    delta = {}
    old = 0
    for x, i, j in board:
        n[(i - j) % 3] += 1
        lengths[j] += 1
        for c in labels(i, j):
            w[c] += 1
        adjusted = n.copy()
        drops = [a - b for a, b in zip(lengths, lengths[1:])]
        if drops[0] == 2:
            adjusted[(lengths[0] - 1) % 3] -= 1
        if drops == [1, 2, 2]:
            adjusted[lengths[0] % 3] -= 1
        gap = min(adjusted) - min(w)
        if gap != old:
            delta[x] = gap - old
        old = gap
    assert delta == {3: 1, 6: -1, 9: 1}
    assert adjusted == [4, 4, 4] and w == [3, 3, 3]


def before(i, j, sigma):
    """Counts before the first swap, up to adding the same number to all three."""
    # Every floor used here is constant on the open Farey interval (19/12, 8/5).
    theta = Fraction(27, 17)
    u = (-sigma) % 3
    w = [1, 0, 0]

    def raw(row, size):
        for a in range(size % 3):
            w[(a - row) % 3] += 1

    for k in range(j):
        raw(k, i + u - floor(theta * (k - j)))
    for k in range(j, j + sigma):
        raw(k, i + u)
    h = 0
    while (length := i - floor(theta * h)) > 0:
        raw(j + sigma + h, length)
        h += 1
    for k in range(4):
        length = i + u - floor(theta * (k - j))
        for a in range(length % 3):
            w[(a - k) % 3] -= 1
            for c in labels(a, k):
                w[c] += 1
    return w


def check_swaps():
    for sigma in (1, 2):
        entries = {}
        rest = Fraction(1)
        for i in range(6):
            for j in range(1, 5):
                weight = 2**i * 3**j
                if weight > 128:
                    continue
                rest -= Fraction(1, weight)
                w = before(i, j, sigma)
                a = labels(i - sigma, j)
                b = ((i - j - sigma) % 3,)

                def cost(add):
                    return min(w[c] + add.count(c) for c in range(3))

                h = cost(a + b) - cost(a) - cost(b) + cost(())
                if h:
                    entries[weight] = h
        total = sum(Fraction(v, k) for k, v in entries.items())
        assert rest == Fraction(151, 2592)
        assert total == {1: Fraction(-19, 81), 2: Fraction(535, 2592)}[sigma]
        print("v mod 3 =", sigma, sorted(entries.items()), "sum", total)


def log_bounds(d, bits):
    """Enclose 2^bits log((d+1)/(d-1)) by summing the atanh series."""
    scale = 1 << bits
    steps = bits // 2 + 1
    lower, power = 0, d
    for k in range(steps):
        lower += (2 * scale) // ((2 * k + 1) * power)
        power *= d * d
    return lower, lower + steps + 2


def cf(n, d):
    while d:
        yield n // d
        n, d = d, n % d


def check_convergents():
    lo2, hi2 = log_bounds(3, 8192)
    lo3, hi3 = log_bounds(2, 8192)
    a, b, c, d = 0, 1, 1, 0
    conv = []
    for left, right in zip(cf(lo3, hi2), cf(hi3, lo2)):
        assert left == right
        a, b, c, d = b, a + b * left, d, c + d * left
        conv.append((b, d, left))
        if len(conv) == 1955:
            break
    assert len(conv) == 1955
    (p, q, _), (r, s, digit), (_, _, following) = conv[-3:]
    assert (digit, following) == (9, 2)
    assert abs(p * s - q * r) == 1
    assert (p + q) % 3 != 0 and (p + q + r + s) % 3 == 0
    assert 19 * q < 12 * p and 5 * p < 8 * q
    assert 19 * s < 12 * r and 5 * r < 8 * s
    assert (q + s) % 3 == 1 and q > 16
    assert p >= (1024 * s).bit_length()
    assert r - 5 * p - 15 > 10**1000
    print("n = 1952, last five digits of p, q, r, s:",
          [x % 100000 for x in (p, q, r, s)])
    print("Certified: a rational density would have denominator > 2^(10^1000).")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    check_initial()
    check_swaps()
    check_convergents()
