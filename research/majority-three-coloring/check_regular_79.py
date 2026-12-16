"""Exact independent check of the 79–82 certificates. Standard library only."""
from fractions import Fraction as F
from math import comb, factorial, ceil

X, L, RHO = F(12500, 10**7), F(131, 125), F(173, 200)
P = 1 / (1 - X)
CAP = {77: 35, 78: 31, 79: 38, 80: 35}
ALLOC = {77: 2240, 78: 2770, 79: 2100, 80: 2700}
# Maximum width, payments at d=0, 5, 14 in 1e-4, five shares at d=10 in 1e-3.
PLANS = {
    78: [
        (0, 20720, 77100, 98500, 30, 137, 405, 989, 956),
        (2, 20920, 75580, 103200, 0, 46, 242, 745, 850),
        (5, 21190, 74150, 110050, 0, 0, 91, 469, 711),
        (10, 26200, 67900, 121400, 0, 0, 0, 186, 519),
        (20, 34800, 56900, 142300, 0, 0, 0, 0, 237),
        (77, 36900, 49000, 193300, 0, 0, 0, 0, 0),
    ],
    77: [
        (5, 22100, 72600, 119000, 0, 0, 14, 316, 624),
        (16, 28600, 63000, 145000, 0, 0, 0, 0, 281),
        (76, 45000, 38700, 210200, 0, 0, 0, 0, 0),
    ],
    79: [
        (6, 28487, 64457, 132826, 0, 0, 0, 228, 562),
        (20, 40449, 48009, 168281, 0, 0, 0, 0, 188),
        (78, 61995, 18381, 232146, 0, 0, 0, 0, 0),
    ],
    80: [
        (3, 21588, 73675, 114218, 38, 0, 116, 544, 758),
        (10, 26300, 66759, 131192, 0, 0, 0, 155, 496),
        (23, 34192, 55173, 159624, 0, 0, 0, 0, 164),
        (79, 48773, 33767, 212154, 0, 0, 0, 0, 0),
    ],
}


def layer(m, j):
    return comb(m, j) * 2**(m-j)


def levels(m, j):
    return sum(layer(m, i) for i in range(j+1))


def shift(n, r):
    """Use binomial totals and check the recurrence and the common denominator."""
    g = [F(0)] + [F(levels(n, j), (n-j)*layer(n, j)) for j in range(r)]
    assert min(g) == 0 and max(g) == g[r]
    assert all((n-j)*g[j+1] == 1 + 2*j*g[j] for j in range(r))
    assert all(factorial(80) % x.denominator == 0 for x in g)
    return g


def plan(m, lo, hi, a, b, c, *shares):
    s = (m + 1) // 2
    assert 0 <= lo <= hi < m and len(shares) == 5
    # At d=14 there are m-15 remaining sites. Represent every possible hit count.
    value = [c] * (m - 14)
    cost = [c] * (m - 14)
    for d in reversed(range(14)):
        n = m - 1 - d
        paid = {0: a, 5: b}.get(d, 0)

        def share(j):
            if j + d >= s - 1:
                return 1000
            if d == 10 and j + d >= s - 6:
                return shares[j + d - s + 6]
            return 0

        miss = [v * share(j) // 1000 for j, v in enumerate(value)]
        hit = [3*v - 2*r for v, r in zip(value, miss)]
        assert all(0 <= r <= v and h + 2*r == 3*v for h, r, v in zip(hit, miss, value))
        hit.insert(0, 0)
        miss.append(0)
        value = [paid + (j*hit[j] + max(0, n-j-hi)*miss[j]) // n for j in range(n + 1)]

        # Price each possible width w. Boundary terms of multiplicity zero are omitted.
        new_cost = []
        for w in range(n + 1):
            inside = w * RHO * cost[w-1] if w else 0
            outside = (n-w) * cost[w] if w < n else 0
            new_cost.append(paid + ceil(L * (inside + outside) / n))
            if w <= hi:
                assert all(n * (v - paid) <= j*hit[j] + max(0, n-j-w)*miss[j]
                           for j, v in enumerate(value))
        cost = new_cost

    g = shift(m, s)
    coverage, j = min((F(value[j], 10000*m) / g[j+1], j) for j in range(s))
    assert coverage >= 1
    for w in range(lo, hi + 1):
        # Check the price again via a hypergeometric average with no rounding.
        def discount(d):
            return sum(comb(w, i) * comb(m-1-w, d-i) * RHO**i
                       for i in range(d + 1)) / comb(m-1, d)

        ideal = a + b * L**5 * discount(5) + c * L**14 * discount(14)
        assert ideal <= cost[w] <= 10000 * CAP[m]

    print("m", m, "width", lo, "to", hi, "max cost in 1e-4", max(cost[lo:hi+1]),
          "min coverage in 1e-6 rounded down", int(coverage * 10**6), "at j", j)


def window(s):
    maximum = 2*s
    Y = F(ALLOC[maximum], 10**7)
    Q = 1 + Y * P
    price = P**2 * Q**(2*(maximum + 2))
    assert 0 < Y < X < 1 and price < L
    print("Window", maximum+1, maximum+2, "price in 1e-12 rounded up", ceil(price * 10**12))
    weights = [F(0)] * s
    for m in range(s, maximum + 1):
        base = F(layer(m, s), 9 * levels(m, s)) * L**2
        if m < maximum - 1:
            n = m - 19
            required = base * L**19 * (1 + n * shift(n, s - 19)[-1] * (L - 1))
            value = F(int(10**7 * required) + 1, 10**7)
        else:
            required = base * (1 + CAP[m] * (L - 1))
            value = F(ALLOC[m], 10**7)
            print("m", m, "required in 1e-12 rounded up", ceil(10**12 * required),
                  "against", int(10**12 * value))
        assert required < value
        weights.append(value)
    for m in range(maximum + 1):
        assert weights[m] <= Y * RHO**(maximum - m)
        assert sum(weights[:m+1]) <= X * RHO**(maximum - m)
    print("weights", s, "to", maximum, "in 1e-7")
    print(*(int(w * 10**7) for w in weights[s:]))
    print("sum in 1e-7", int(sum(weights) * 10**7), "against", int(X * 10**7))
    assert sum(weights) == F(12479 if s == 39 else 11615, 10**7)


def verify():
    assert set(PLANS) == set(CAP) == set(ALLOC) == {77, 78, 79, 80}
    for m, rows in sorted(PLANS.items()):
        lo = 0
        for row in rows:
            plan(m, lo, *row)
            lo = row[0] + 1
        assert lo == m
    window(39)
    window(40)
    print("PASS degrees 79 to 82")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    verify()
