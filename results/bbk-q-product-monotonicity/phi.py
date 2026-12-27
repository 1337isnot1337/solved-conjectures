"""Certified bound Phi/c < 0.39 for 6 <= a <= 24 and all b >= a (Section 3 of the proof).

Phi is the sum of |R_zeta| over the poles zeta != 1 of P_{a,b}. The part of order d is
    Phi_d(a,b)/c = 2 sum_l prod_{d !| M_j}|1-zeta^{M_j}| / prod_{d !| x_j}|1-zeta^{x_j}| * prod_{d !| x_j} x_j / prod_{d !| M_j} M_j
with zeta = exp(2 pi i l/d), l < d/2 prime to d, if d divides one more x_j than M_j, and 0 otherwise.
Under b -> b+d every M_j grows by 2d. So the residues stay the same and Phi_d/c decreases. Hence
    Phi/c <= sum_d max_{a <= b < a+d} Phi_d(a,b)/c    for all b >= a.
If this sum is too large, all b < a + (2a+1) are treated one by one, and for b >= 3a+1 each part is at most
its value at b-d. All logarithms are integers in units of 2^-60, rounded outward from mpmath.iv.
"""
import sys
from fractions import Fraction as F
from math import gcd
from mpmath import iv

if not __debug__:
    sys.exit('run without -O, the assertions are part of the check')
iv.dps = 40
A0, A1 = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (6, 24)
UNIT, GRID = 1 << 60, 1 << 48  # exponentials are taken on multiples of 2^-12


def ends(x):
    """integers l, u with l <= x*2^60 <= u for every x in the interval"""
    r = []
    for sign, man, exp, _ in x._mpi_:
        assert man or not exp
        r.append(F(-int(man) if sign else int(man)) * F(2) ** exp * UNIT)
    return r[0].numerator // r[0].denominator, -(-r[1].numerator // r[1].denominator)


_exp = {}


def exp_up(e):
    """fraction >= exp(e/2^60)"""
    k = -(-e // GRID)
    if k not in _exp:
        _exp[k] = F(ends(iv.exp(iv.mpf(k) / 4096))[1], UNIT)
    return _exp[k]


LOG = {n: ends(iv.log(iv.mpf(n))) for n in range(3, 10 * A1 + 10, 2)}
CHORD = {d: [None] + [ends(iv.log(2 * iv.sin(iv.pi * min(r, d - r) / d))) for r in range(1, d)] for d in range(3, 2 * A1 + 2, 2)}


def table(a):
    """parts[d][i] >= Phi_d(a, a+i)/c for 0 <= i < d"""
    parts = {}
    for d in range(3, 2 * a + 2, 2):
        xs = [x for x in range(3, 2 * a + 2, 2) if x % d]
        logx = sum(LOG[x][1] for x in xs)
        nx = a - len(xs)
        rows = []  # lower part of the exponent that does not depend on l
        for b in range(a, a + d):
            Ms = [M for M in range(2 * b + 3, 2 * b + 2 * a, 2)]
            nm = sum(M % d == 0 for M in Ms)
            assert nx - nm in (0, 1) or nx < nm
            rows.append(None if nx <= nm else logx - sum(LOG[M][0] for M in Ms if M % d))
        tot = [F(0)] * d
        for l in range(1, (d + 1) // 2):
            if gcd(l, d) > 1:
                continue
            c = CHORD[d]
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
        parts[d] = tot
    return parts


good, top = True, (F(0), None)
for a in range(A0, A1 + 1):
    parts = table(a)
    val, how = sum(max(p) for p in parts.values()), 'sum of maxima, all b'
    if val >= F(39, 100):
        # b = a+i with i < 2a+1, reduced modulo d (the parts decrease), then b >= 3a+1 through b-d
        val = max(sum(p[i % d] for d, p in parts.items()) for i in range(2 * a + 1))
        step = {d: [F(0)] * d for d in parts}
        for d, p in parts.items():
            for i in range(d):
                num = den = 1
                for M in range(2 * (a + i) + 3, 2 * (a + i) + 2 * a, 2):
                    if M % d:
                        num, den = num * M, den * (M + 2 * d)
                step[d][i] = p[i] * F(num, den)
        val = max(val, sum(max(p) for p in step.values()))
        how = 'b <= 3a one by one, b >= 3a+1 with one step'
    ok = val < F(39, 100)
    good &= ok
    top = max(top, (val, a), key=lambda t: t[0])
    print('a=%d Phi/c <= %.4g (%s) %s' % (a, float(val), how, 'ok' if ok else 'FAIL'))
    sys.stdout.flush()
print('largest bound %.5f at a=%d' % (float(top[0]), top[1]))
print('ALL OK' if good else 'FAILED')
sys.exit(0 if good else 1)
