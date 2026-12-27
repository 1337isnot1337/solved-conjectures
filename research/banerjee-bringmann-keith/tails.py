"""Finite part of the proof of Conjecture 5.4 for 3 <= a <= 80 (NUMERATORS.md, Section 4).

Usage: python3 tails.py [A0 A1]      default 3 80. Reads pairs.json from the directory of this file.

For every a < b < B(a), with B(a) = 2a^2-2a-1 for a <= 5 and a^2+3a for a >= 6, one of these is checked.
 criterion    2 sum_{d>=5} Phi_d(a,b) + tau(a) <= lower bound for y(N), y(N-1), y(N-2), N = (a-1)(b-1).
              For a <= 8 the y(m) are computed here, together with y(m) >= 0 for m <= N.
              For a >= 9 the lower bound is c/r, r = floor(sqrt((a-1)(b-1)(a+b+2)/3)), from steps.cpp.
              For a >= 45 the bound of Lemma 8.1 replaces the sum over d.
 certificate  integer polynomials w_1, ..., w_a >= 0 in pairs.json with
              prod_{j<a}(1-q^(2b+1+2j)) = sum_j w_j prod_{i != j}(1-q^(2i+1)).
Phi_d(a,b) is the sum of |R_zeta| over the poles of order d. With zeta = exp(2 pi i l/d),
 |R_zeta|/c = prod_{d !| M_j}|1-zeta^{M_j}| / prod_{d !| x_j}|1-zeta^{x_j}| * prod_{d !| x_j} x_j / prod_{d !| M_j} M_j.
Under b -> b+kd only the last product changes. Each factor M_j/(M_j+2kd) is at most the factor of the largest M_j.
Logarithms are integers in units of 2^-60, rounded outward from mpmath.iv. All other numbers are integers or fractions.
"""
import json
import os
import sys
from fractions import Fraction as F
from math import gcd, isqrt, prod
from mpmath import iv

if not __debug__:
    sys.exit('run without -O, the assertions are part of the check')
iv.dps = 40
A0, A1 = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (3, 80)
UNIT, GRID, SC = 1 << 60, 1 << 48, 1 << 100  # exponentials are taken on multiples of 2^-12, sums in units of 2^-100
LAST = 44  # largest a treated with the sum over d


def ends(x):
    """integers l, u with l <= x*2^60 <= u for every x in the interval"""
    r = []
    for sign, man, exp, _ in x._mpi_:
        assert man or not exp
        r.append(F(-int(man) if sign else int(man)) * F(2) ** exp * UNIT)
    return r[0].numerator // r[0].denominator, -(-r[1].numerator // r[1].denominator)


_exp = {}


def exp_up(e):
    """integer >= exp(e/2^60) 2^100"""
    k = -(-e // GRID)
    if k not in _exp:
        _exp[k] = ends(iv.exp(iv.mpf(k) / 4096))[1] << 40
    return _exp[k]


top = min(A1, LAST)
LOG = {n: ends(iv.log(iv.mpf(n))) for n in range(3, 8 * top + 10, 2)}
CHORD = {d: [None] + [ends(iv.log(2 * iv.sin(iv.pi * min(r, d - r) / d))) for r in range(1, d)] for d in range(5, 2 * top + 2, 2)}


def table(a):
    """parts[d][i] = (u, e): Phi_d(a, a+i)/c <= u/2^100 and e of the M_j are not divisible by d, for 0 <= i < d"""
    parts = {}
    for d in range(5, 2 * a + 2, 2):
        xs = [x for x in range(3, 2 * a + 2, 2) if x % d]
        logx = sum(LOG[x][1] for x in xs)
        nx = a - len(xs)
        rows, cnt = [], []
        for b in range(a, a + d):
            Ms = range(2 * b + 3, 2 * b + 2 * a, 2)
            nm = sum(M % d == 0 for M in Ms)
            assert nx - nm <= 1
            cnt.append(a - 1 - nm)
            rows.append(None if nx <= nm else logx - sum(LOG[M][0] for M in Ms if M % d))
        tot = [0] * d
        c = CHORD[d]
        for l in range(1, (d + 1) // 2):
            if gcd(l, d) > 1:
                continue
            den = sum(c[l * x % d][0] for x in xs)
            pre = [0]  # upper sums of log|1-zeta^n| over odd n = 1, 3, 5, ...
            for i in range(2 * d + a):
                r = l * (2 * i + 1) % d
                pre.append(pre[-1] + (c[r][1] if r else 0))
            for i in range(d):
                if rows[i] is not None:
                    b = a + i  # M runs over the odd numbers with index b+1, ..., b+a-1
                    k = (b + 1) // d  # shift by full periods
                    tot[i] += 2 * exp_up(rows[i] - den + pre[b + a - k * d] - pre[b + 1 - k * d])
        parts[d] = list(zip(tot, cnt))
    return parts


def tau(a):
    D = range(3, 2 * a + 2, 2)
    return sum(sum(1 for e in D if (e < d and d % e == 0) or (e > d and e % d == 0)) for d in D if d >= 5)


def poly(factors):
    """product of 1-q^n over the given n"""
    p = [1]
    for n in factors:
        p += [0] * n
        for m in range(len(p) - 1, n - 1, -1):
            p[m] -= p[m - n]
    return p


def certificate(a, b, w):
    assert len(w) == a
    left = poly(range(2 * b + 3, 2 * b + 2 * a, 2))
    right = [0] * (len(left) + sum(len(t) for t in w) + a * a + 2 * a)
    for j, t in enumerate(w):
        assert all(type(v) is int and v >= 0 for v in t)
        o = poly(2 * i + 3 for i in range(a) if i != j)
        for i, v in enumerate(t):
            if v:
                for m, u in enumerate(o):
                    right[i + m] += v * u
    return right[:len(left)] == left and not any(right[len(left):])


def lemma81(a):
    """fraction >= the right side of Lemma 8.1"""
    X = lambda x: iv.mpf(F(x).numerator) / iv.mpf(F(x).denominator)
    v = X(F((2 * a + 1) ** 2) / (F(7, 10) * 4 ** a)) * (X(F(2 * a, 3)) * iv.exp(X(F(2 * a, 3) + 2))
                                                       + X(F(149, 10 * a)) * iv.exp(X(F('0.9694') * a)))
    return F(ends(v)[1], UNIT)


pairs = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'pairs.json')))
good, used, total = True, [], 0
for a in range(A0, A1 + 1):
    B = 2 * a * a - 2 * a - 1 if a <= 5 else a * a + 3 * a
    t, listed, worst = tau(a), 0, None
    parts = table(a) if a <= LAST else None
    lem = lemma81(a) if a > LAST else None
    y = [1] + [0] * ((a - 1) * (B - 2)) if a <= 8 else None
    for b in range(2, B):
        if y:  # Y(a,b) = Y(a,b-1) (1-q^(2a+2b-1))/(1-q^(2b+1)), Y(a,1) = 1
            M, x = 2 * a + 2 * b - 1, 2 * b + 1
            for m in range(len(y) - 1, M - 1, -1):
                y[m] -= y[m - M]
            for m in range(x, len(y)):
                y[m] += y[m - x]
        if b <= a:
            continue
        total += 1
        N, c = (a - 1) * (b - 1), F(prod(range(2 * b + 3, 2 * b + 2 * a, 2)), prod(range(3, 2 * a + 2, 2)))
        if parts:
            s = 0
            for d, p in parts.items():
                i = (b - a) % d
                u, e = p[i]
                s += -(-u * (4 * a + 2 * i - 1) ** e // (2 * a + 2 * b - 1) ** e)
            osc = 2 * F(s, SC) * c + t
        else:
            osc = 2 * lem * c + t
        low = min(y[N - 2:N + 1]) if y else c / isqrt((a - 1) * (b - 1) * (a + b + 2) // 3)
        if osc <= low and (not y or min(y[:N + 1]) >= 0):
            worst = osc / low if worst is None else max(worst, osc / low)
            continue
        key = '%d,%d' % (a, b)
        ok = key in pairs and certificate(a, b, pairs[key])
        if not ok:
            print('FAIL a=%d b=%d' % (a, b))
        good, listed = good and ok, listed + 1
        used.append(key)
    print('a=%d b=%d..%d: criterion %d, largest quotient %s, certificates %d'
          % (a, a + 1, B - 1, B - 1 - a - listed, '-' if worst is None else '%.3f' % float(worst), listed))
    sys.stdout.flush()
print('pairs', total, 'certificates used', len(used))
print('ALL OK' if good else 'FAILED')
if not good:
    print('needed', ' '.join(used))
sys.exit(0 if good else 1)
