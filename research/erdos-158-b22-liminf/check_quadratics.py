"""Integer-only checks for rounded-quadratics.md. Run with assertions enabled."""

from math import isqrt


def irrational_center(t):
    d, e = 408, 985
    m, n = 577, 1393  # nearest integers to d sqrt(2), e sqrt(2)
    assert abs(m * m - 2 * d * d) == abs(n * n - 2 * e * e) == 1
    v = (-pow(e, -1, d)) % d + d * t
    w = (1 + e * v) // d
    u, z = v + d, w + e
    assert u * w - z * v == 1
    c = u**2 + v**2 + m
    f = z**2 + w**2 + n
    a, b = v * f - w * c, u * f - z * c
    assert a * u - b * v == -c and a * z - b * w == -f
    return [(a, b), (a + 2 * u, b - 2 * v), (a + 2 * z, b - 2 * w)]


def times(x, y):
    a, b = x
    c, d = y
    return a * c - b * d, a * d + b * c


def rational_center(t):
    # Shift one half, with w = 1 + i in the Gaussian construction.
    out = []
    for j in range(3):
        v = (1, 1)
        for k in range(3):
            v = times(v, (2 * t + 1 + 2 * k, -2 if j == k else 2))
        x, y = v
        assert x % 2 == y % 2 == 1
        out.append(((x - 1) // 2, (y - 1) // 2))
    assert len({a * (a + 1) + b * (b + 1) for a, b in out}) == 1
    return out


def term(i, mode):
    # floor(integer + k sqrt(2) + sqrt(i)), with an exact radical comparison.
    a, k = [(i * i, 2 * i), (4 * i, i * i), (i * i + i, 0), (0, i * i + i)][mode]
    if k == 0:
        return a + isqrt(i)
    p = isqrt(2 * k * k) + isqrt(i) + 1
    d = p * p - 2 * k * k - i
    carry = d <= 0 or d * d <= 8 * k * k * i
    return a + p - 1 + int(carry)


def sample(mode):
    hits = []
    for t in range(60, 360):
        pairs = (irrational_center if mode < 2 else rational_center)(t)
        assert len({i for pair in pairs for i in pair}) == 6
        assert all(0 < a < b for a, b in pairs)
        sums = {term(a, mode) + term(b, mode) for a, b in pairs}
        if len(sums) == 1:
            hits.append((t, sums.pop()))
    assert len(hits) > 0 and len(set(s for _, s in hits)) == len(hits)
    return len(hits), hits[0]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    for j in range(4):
        print(j, sample(j))
