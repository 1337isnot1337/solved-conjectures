"""Independent occupancy count for the strict local maxima in stationary.md."""
from collections import defaultdict
from fractions import Fraction as Q
from math import comb


def layers(t, m, marked):
    # Track total number of sets and sum of their within-group pair counts.
    counts = {(int(marked), 0): (1, 0)}
    for _ in range(t):
        following = defaultdict(lambda: (0, 0))
        for (size, excess), (ways, pairs) in counts.items():
            for j in range(5 - int(marked) - excess):
                mult = comb(m, j)
                if marked and j == 3:
                    mult = comb(m, 2) // 3
                key = size + j, excess + max(j - 2, 0)
                n, s = following[key]
                following[key] = (n + mult * ways, s + mult * (pairs + comb(j, 2) * ways))
        counts = following
    return [tuple(sum(row[i] for (size, _), row in counts.items() if size == j)
                  for j in range(2 * t, 2 * t + 3)) for i in range(2)]


def check(t, m):
    assert m >= 7 and (m & (m + 1)) == 0
    (a, b, c), raw = layers(t, m, False)
    (u, v, w), extra = layers(t, m, True)
    numerator = 2*v*a*c - b*(u*c + a*w)
    slope = 2*u*w*b - v*(u*c + a*w)
    assert slope < 0 and numerator < 0
    weight = Q(numerator, slope)
    total = [a + weight*u, b + weight*v, c + weight*w]
    ratio = total[0]*total[2] / total[1]**2
    points = t*m
    k, ell = 2*t+1, points-2*t
    probs = [weight*x/y for x, y in zip((u, v, w), total)]
    down = probs[0] - probs[1]
    assert down == probs[1] - probs[2] and probs[2] > 0
    assert down > max(probs[1]/k, (1-probs[1])/ell)
    assert u*c > v*b
    marginal = [(j-p)/points for j, p in zip(range(k-1, k+2), probs)]
    up = marginal[2] - marginal[1]
    assert up > max(marginal[1]/k, (1-marginal[1])/ell)
    within = [(x+weight*y)/z for x, y, z in zip(raw, extra, total)]
    allpairs = [comb(j, 2)-(j-1)*p for j, p in zip(range(k-1, k+2), probs)]
    same = [x/(t*comb(m, 2)) for x in within]
    different = [(x-y)/(comb(t, 2)*m*m) for x, y in zip(allpairs, within)]

    def second(p):
        return p[0]+p[2]-2*p[1]

    assert 0 < (m-1)*second(same) < m*second(different)
    for column in (same, different):
        assert column[2] > column[1]
        assert column[0] - column[1] + 2*up > 0
    assert ratio < Q(k*ell, (k+1)*(ell+1))
    assert ratio > Q(3, 5) if t == 3 else ratio < Q(3, 5)
    return ratio


if __name__ == "__main__":
    for exponent in (12, 20, 32):
        m = 2**exponent - 1
        ratios = [check(t, m) for t in range(3, 17)]
        print("group size", m, "checked t = 3 through 16")
        print("t = 4 and t = 3 ratios", *(float(x) for x in (ratios[1], ratios[0])))
