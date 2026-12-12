"""Exact second moments for the seven-point block at order 37."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import ceil, comb, factorial, prod

N = 37
T = 10
PAIRS = comb(N, 2)
SCALE = 10**12

# a, beta_1,...,beta_10, lambda_3, lambda_4 in hundred-thousandths
PRICES = [
    (-61640, -8751, -10246, -8214, -12173, -11426, -17534, -15022,
     -22982, -18149, -24162, 0, 100000),
    (-62967, -6915, -10585, -8424, -12502, -11532, -17934, -15241,
     -23970, -18087, -25761, 16547, 100000),
    (-60482, -5584, -10702, -8446, -12481, -11450, -17791, -15298,
     -23933, -18053, -23347, 75432, 100000),
    (-60155, -4496, -10260, -8389, -12390, -11139, -17323, -15162,
     -23642, -18048, -21019, 100000, 93687),
]


def ways(j):
    return factorial(3*j) // (6**j * factorial(j))


FRAMES = comb(N, 7) * ways(T)


def pair_weights(w, beta):
    """Integral numerator for each possible ordered pair of ordinary sides."""
    coeff = Counter()
    for ell in range(-2, 4):
        if ell == -2:
            hub = (0, 0, 0, 7)
        elif ell == -1:
            hub = (0, 3, 0, 4)
        else:
            hub = (ell, 3-ell, 3-ell, 1+ell)
        for i, j, k in product(range(T+1), repeat=3):
            if i+j+k > T:
                continue
            blocks = (i, j, k, T-i-j-k)
            cells = [h+3*b for h, b in zip(hub, blocks)]
            size = cells[0]+cells[1], cells[0]+cells[2], cells[0]
            left = w if ell != -2 else 35*beta[i+j]
            right = w if ell >= 0 else 35*beta[i+k]
            count = prod(comb(v, h)*ways(b) for v, h, b in zip(cells, hub, blocks))
            coeff[size] += count * left * right * (2 if ell == -1 else 1)
    return coeff


def same_label(a, b, meet):
    cells = meet, a-meet, b-meet, N-a-b+meet
    if sum(v % 2 for v in cells) != 1:
        return 0
    return factorial(18) // prod(factorial(v//2) for v in cells)


@cache
def second_sides(s, h, alpha, mate):
    """For a fixed first side, tally ordinary second sides by size and intersection."""
    a = 2*s-alpha
    inside = h - (alpha+mate == 2)
    cross = 2*(s-h) - (alpha+mate == 1)
    outside = 19-2*s+h - (alpha+mate == 0)
    assert min(inside, cross, outside) >= 0 and inside+cross+outside == 18
    result = Counter()
    for b in range(3, 34, 3):
        for x in range(min(inside, b//2)+1):
            for y in range(max(0, b//2-x-outside), min(cross, b//2-x)+1):
                z = b//2-x-y
                meet = 2*x+y+(b%2)*mate
                result[a, b, meet] += comb(inside, x)*comb(cross, y)*comb(outside, z)
    return result


@cache
def all_types():
    from cut_transfer import rooted
    from joint_transfers import supports

    rows = []
    for cycles in rooted(19):
        q = Counter()
        hist = supports(cycles)
        assert sum(hist.values()) == 2**19
        for (s, h, root, mate, _), count in hist.items():
            if 2*s-root in range(3, 34, 3):
                q[s, h, root, mate] += count
        rows.append((cycles, q))
    return rows


def expectation(b, j):
    u = b+3*j
    return F(N*comb(T, j)*comb(18, u//2), comb(N, u))


@cache
def conditional(q, g, h):
    """Conditional first moments given B in the hub. g labels close B."""
    if q == 3:
        colors = {(1, 1): g, (1, 0): 3-g, (0, 1): 3-g, (0, 0): N-6+g}
    else:
        colors = {(2, 0): g, (1, 1): h, (1, 0): 6-2*g-h,
                  (0, 1): 4-h, (0, 0): N-10+g+h}
    assert sum(colors.values()) == N and min(colors.values()) >= 0

    def entry(b, j):
        u = b+3*j
        total = F(0)
        for (r, a), count in colors.items():
            cross = q-2*r-a
            outside = 18-r-cross
            for x in range(r+1):
                for y in range(cross+1):
                    k = 2*x+y+a*(u%2)
                    z = u//2-x-y
                    if k > b or b-k > 7-q or not 0 <= z <= outside:
                        continue
                    tally = count*comb(r, x)*comb(cross, y)*comb(outside, z)
                    total += F(tally*comb(7-q, b-k), comb(7, b)*comb(N-q, u-k))
        return comb(T, j)*total

    return ([entry(3, j) for j in range(T+1)], [entry(0, j) for j in range(1, T+1)])


def corrections(a, w, beta, discounts):
    slope = {}
    for q in (3, 4):
        for g in (2, 3):
            for h in range(1 if q == 3 else 7-2*g):
                sides, closed = conditional(q, g, h)
                ez = a+w*sum(sides)+sum(p*v for p, v in zip(beta[1:], closed))
                ed = F(2, 3)*w*(discounts[3]*sides[0]+discounts[4]*sides[-1])
                wt = w*discounts[q]
                ed -= wt*(F(2*g, 3)-(g-1))/35
                slope[q, g, h] = wt*(g-1)*(ed-2*ez)/comb(N, q)
    square = max(v/comb(g, 2) for (q, g, h), v in slope.items() if q == 4)
    return slope[3, 2, 0], slope[3, 3, 0], square


def bound(price):
    scale = 100000
    a, *middle, l3, l4 = price
    assert a <= scale and 0 <= l3 <= scale and 0 <= l4 <= scale
    beta = [0] + middle
    w = scale-a
    d2, d3, d4 = corrections(F(a, scale), F(w, scale), [F(b, scale) for b in beta],
                             {3: F(l3, scale), 4: F(l4, scale)})
    first = sum(w*expectation(3, j) + beta[j]*expectation(0, j) for j in range(T+1))
    weights = pair_weights(w, beta)
    den = FRAMES * 35**2 * scale**2
    diag = sum(v*same_label(*key) for key, v in weights.items())
    common = (a*a+2*a*first)/scale**2 + F(N*diag, den)

    @cache
    def transfer(key):
        return sum(v*weights[p] for p, v in second_sides(*key).items())

    max_cost = {}
    for cycles, histogram in all_types():
        value = sum(count*transfer(key) for key, count in histogram.items())
        raw = common+F(N*(N-1)*value, den)
        adj = raw + d4*PAIRS*cycles[1:].count(2)
        root = cycles[0] == 2
        if root not in max_cost or adj > max_cost[root]:
            max_cost[root] = adj

    def maximum(m):
        values = []
        for z in (max(0, PAIRS-2*m), (PAIRS-m)//2):
            p = F(PAIRS-m+z, PAIRS)
            values.append((1-p)*max_cost[False]+p*max_cost[True]+(PAIRS-m-2*z)*d2+z*d3)
        return max(values)

    return maximum


def obstruction():
    bounds = [bound(price) for price in PRICES]
    return {m: ceil(SCALE*min(cost(m) for cost in bounds)) for m in range(222, 667)}
