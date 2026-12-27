"""Certified numerical constants for Sections 3 and 5 to 8 of the proof.

Usage: python3 cert.py PART      with PART one of I, II, Delta, outerB, Phi, or no argument for all parts.

Every grid point, bound and sum is an exact fraction (fractions.Fraction). Values of transcendental functions
are enclosed with the interval arithmetic of mpmath.iv and rounded outward to multiples of 2^-80 by lo() and
hi(). All comparisons are between fractions. No ordinary floating-point number enters a bound; floats are
only used for printing. A failed claim gives exit status 1.
"""
import sys
from fractions import Fraction as F
from mpmath import iv

if not __debug__:
    sys.exit('run without -O, the assertions are part of the check')
iv.dps = 40
SCALE = 1 << 80


def X(x):
    """Interval enclosing the fraction x (an interval is returned unchanged)."""
    if isinstance(x, (int, F)):
        x = F(x)
        return iv.mpf(x.numerator) / iv.mpf(x.denominator)
    return x


def _exact(end):
    sign, man, exp, _ = end
    man = int(man)
    if man == 0:
        assert exp == 0, 'endpoint is not finite'
        return F(0)
    v = F(man) * (F(2) ** exp)
    return -v if sign else v


def lo(x):
    """Fraction that is at most every point of the interval x."""
    v = _exact(X(x)._mpi_[0]) * SCALE
    return F(v.numerator // v.denominator, SCALE)


def hi(x):
    """Fraction that is at least every point of the interval x."""
    v = _exact(X(x)._mpi_[1]) * SCALE
    return F(-((-v.numerator) // v.denominator), SCALE)


pi = iv.pi
exp = lambda x: iv.exp(X(x))
log = lambda x: iv.log(X(x))
sqrt = lambda x: iv.sqrt(X(x))
sin = lambda x: iv.sin(X(x))
cos = lambda x: iv.cos(X(x))
sinh = lambda x: (exp(x) - exp(-X(x))) / 2
cosh = lambda x: (exp(x) + exp(-X(x))) / 2
lcoth = lambda x: log(cosh(x) / sinh(x))
pow72 = lambda x: X(x) ** 3 * sqrt(x)  # x^(7/2)


def h(b):
    """h(b) = (b/2)^2/sinh^2(b/2), decreasing in b >= 0."""
    return X(1) if b == 0 else (X(b) / 2 / sinh(X(b) / 2)) ** 2


def g3(b):
    """g_3(b) = 2(b/2)^3 cosh(b/2)/sinh^3(b/2), decreasing in b >= 0."""
    return X(2) if b == 0 else 2 * (X(b) / 2) ** 3 * cosh(X(b) / 2) / sinh(X(b) / 2) ** 3


def sinc2(r):
    """(sin r / r)^2, decreasing on [0, pi]."""
    return X(1) if r == 0 else (sin(r) / X(r)) ** 2


results = []


def show(v):
    return '' if v is None else ', '.join('%.6g' % float(x) for x in (v if isinstance(v, tuple) else (v,)))


def less(name, a, b):
    """Claim a < b, where a is an interval or a fraction and so is b."""
    a, b = (hi(a) if not isinstance(a, F) else a), (lo(b) if not isinstance(b, F) else b)
    ok = a < b
    results.append(ok)
    print(('ok   ' if ok else 'FAIL ') + name + '   [%s < %s]' % (show(a), show(b)))
    sys.stdout.flush()


def part_I():
    # Lemma 5.4(ii) and Lemma 5.5(ii): both functions increase in the argument, which is at most 1.5141.
    less('1.5(1+1.5/160) <= 1.5141', F(3, 2) * (1 + F(3, 320)), F('1.5141'))
    y = F('1.5141')
    less('(1/y - cot y)(3/y) <= 1.2 at y = 1.5141', (1 / X(y) - cos(y) / sin(y)) * 3 / X(y), F('1.2'))
    s = X(0)
    for n in range(1, 60):
        s += 1 / (X(n) ** 4 * (1 - (X(y) / (pi * n)) ** 2))
    s += X(F('1.001')) / (3 * X(59) ** 3)  # n >= 60
    less('n >= 60: 1/(1-(y/(pi n))^2) <= 1.001', 1 / (1 - (X(y) / (60 * pi)) ** 2), F('1.001'))
    less('k(1.5141) <= 1.29', 90 / pi ** 4 * s, F('1.29'))
    less('v < 0.65 in Lemma 5.5(ii)', 2 * X(1 + F(3, 320)) / pi, F('0.65'))
    less('w < 0.49 in Lemma 5.5(ii)', X(y) / pi, F('0.49'))
    less('Lemma 5.3: (2A+3)1.5/B < pi', F(3, 2) * (2 + F(3, 80)), pi)
    less('Lemma 5.3: (2S+3)1.5/B < 2 pi', F(3, 2) * (4 + F(3, 80)), 2 * pi)
    # kappa_1(tau) = sinc^2(1.5 tau) * (-d/dtau) h(4 tau)/4 on the grid tau = i/n
    n, A = 400, 80
    H = [h(F(4 * i, n)) for i in range(n + 1)]
    S = [sinc2(F(3 * i, 2 * n)) for i in range(n + 1)]
    up = [max(F(0), hi(S[i] * (H[i] - H[i + 1]))) / 4 for i in range(n)]
    dn = [max(F(0), lo(S[i + 1] * (H[i] - H[i + 1]))) / 4 for i in range(n)]
    K1 = sum(up)
    q = lambda al: sum(min(F(i, n), al, 1 - F(i + 1, n)) * dn[i] for i in range(n)) / al  # lower bound for q(al)
    less('K_1 <= 0.14', K1, F('0.14'))
    grid = [F(1, 100), F(1, 20)] + [F(j, 20) for j in range(2, 11)]
    prev, worst, worst1, worst2 = F(0), F(0), F(0), F(0)
    for al in grid:  # alpha_0 in [prev, al]
        qe = q(al) - F(5, 2) * K1 / A
        assert qe > 0
        chi = F(1) if prev == 0 else (1 - (1 - prev) ** 5) / (5 * prev)
        Bmin, r = 80 * (1 - al) / al, al / (1 - al)
        R = hi(X(F(15, 2) * (2 * F('1.29') / 45) ** 2 * chi ** 2 * (1 + 2 / Bmin) ** 8 / A)
               * sqrt(F('0.4') * (1 - prev) * (1 + F(4, 160))) / pow72(qe))
        R1 = hi(3 * sqrt(X(F('0.4') * A * (1 + r + F(4, 80))) / (2 * pi)) * exp(-F(9, 8) * A * qe))
        assert F(9, 8) * A * qe > F(1, 2)  # so that R_I' decreases in A
        print('   alpha_0 in [%.2f, %.2f]: q >= %.4f, R_I <= %.4f, R_I\' <= %.5f' % (prev, al, q(al), R, R1))
        worst, worst1, worst2, prev = max(worst, R + R1), max(worst1, R), max(worst2, R1), al
    assert prev == F(1, 2)
    less("R_I + R_I' <= 0.30", worst, F('0.30'))
    less('Case I: 1 - 0.30 - e^{-18} >= 0.69', F('0.69') + F('0.30') + hi(exp(-18)), F(1))


def part_II():
    # grid beta_i = i/100; p = 5j/100; Omega_p in units of 1/100 is an integer on the grid
    n, n35, A = 600, 350, 80
    H = [h(F(i, 100)) for i in range(n + 1)]
    S4 = [sinc2(F(i, 400)) for i in range(n + 1)]
    S2 = [sinc2(F(i, 200)) for i in range(n35 + 1)]
    W4 = [max(F(0), lo(S4[i + 1] * (H[i] - H[i + 1]))) for i in range(n)]
    W2 = [max(F(0), lo(S2[i + 1] * (H[i] - H[i + 1]))) for i in range(n35)]
    I0 = sum(hi(S4[i] * (H[i] - H[i + 1])) for i in range(n))
    I1 = sum(hi(S2[i] * (H[i] - H[i + 1])) for i in range(n35))

    def om(j, W):
        """lower bound for the integral of Omega_p sinc^2 (-h') with p = j/20; Omega_p increases in p"""
        pp, M = 5 * j, max(400, 10 * j)
        return sum(max(0, min(i, pp, M - i - 1)) * w for i, w in enumerate(W)) / 100

    # upper sums for int_0^p h and int_0^p g_3 on the grid j/20
    HH, GG = [F(0)], [F(0)]
    for j in range(240):
        HH.append(HH[-1] + hi(h(F(j, 20))) / 20)
        GG.append(GG[-1] + hi(g3(F(j, 20))) / 20)
    minY = None
    # p <= 1/2, where 2 sigma = p/A, Omega_p/p decreases in p, G <= 2p and H <= p
    c0 = om(10, W4) * 2 - I0 * F(5, 2) / A
    c1 = om(10, W2) * 2 - I1 * F(5, 2) / A
    assert c0 > 0 and c1 > 0
    R = hi(X(F(15, 72) * 4 / A) / pow72(c0))
    Y = A * c1
    R1 = hi(2 * exp(-Y / 8) * X(min(F(1, 2), 2 / Y)) * sqrt(X(A) / (2 * pi)))
    print("   p <= 1/2: R_II <= %.4f, R_II' <= %.4f, Y >= %.2f" % (R, R1, Y))
    worst, minY = R + R1, Y
    for j in range(10, 240):  # p in [j/20, (j+1)/20], the last cell is [11.95, infinity)
        last, p2 = j == 239, F(j + 1, 20)
        Hu, Gu = (hi(pi ** 2 / 3), hi(pi ** 2)) if last else (HH[j + 1], GG[j + 1])
        s2 = F(1, 40) if last else min(p2 / A, F(1, 40))  # upper bound for 2 sigma
        reach = p2 * (1 + F(3, 160))
        D1 = om(j, W4) - F(5, 2) * s2 * I0 - (F('0.002') if last or reach > 6 else 0)
        D2 = om(j, W2) - F(5, 2) * s2 * I1 - (F('0.07') if last or reach > F(7, 2) else 0)
        assert D1 > 0 and D2 > 0
        R = hi(X(F(15, 72) * Gu ** 2 * s2) * sqrt(Hu) / pow72(D1))
        Y = D2 / s2
        R1 = hi(2 * exp(-Y / 8) * X(min(F(1, 2), 2 / Y)) * sqrt(X(Hu / s2) / (2 * pi)))
        if j % 20 == 10 or last:
            print("   p in [%.2f, %s]: R_II <= %.4f, R_II' <= %.4f, Y >= %.2f"
                  % (j / 20, 'inf)' if last else '%.2f' % p2, R, R1, Y))
        worst, minY = max(worst, R + R1), min(minY, Y)
    less("Y >= 4 in every cell (R_II' increases with sigma)", F(4), minY)
    less("R_II + R_II' <= 0.54", worst, F('0.54'))
    less('Case II: 1 - 0.54 - e^{-9} >= 0.45', F('0.45') + F('0.54') + hi(exp(-9)), F(1))
    less('H(2) >= 1.8', F('1.8'), sum(lo(h(F(i + 1, 500))) for i in range(1000)) / 500)
    less('h(4 pi)/8 <= d_{1/2}(6)', h(4 * pi) / 8, log(1 + h(F(6)) * sinc2(F(3, 2)) / 4) / 2)
    less('h(2 pi)/2 <= log(1+h(3.5)sinc^2(1.75))/2', h(2 * pi) / 2, log(1 + h(F(7, 2)) * sinc2(F(7, 4))) / 2)
    # int_{2z}^infinity h <= 8 e^{-2z}(z^2/2+z/2+1/4)/(1-e^{-2z})^2
    tail = lambda z: 8 * exp(-2 * z) * X(z ** 2 / 2 + z / 2 + F(1, 4)) / (1 - exp(-2 * z)) ** 2
    less('11.84 <= 6 + 6/(1+3/160) - 1/40', F('11.84'), 6 + 6 / (1 + F(3, 160)) - F(1, 40))
    less('6.91 <= 3.5 + 3.5/(1+3/160) - 1/40', F('6.91'), F(7, 2) + F(7, 2) / (1 + F(3, 160)) - F(1, 40))
    less('int_{11.84}^inf h <= 0.002', tail(F('5.92')), F('0.002'))
    less('int_{6.91}^inf h <= 0.07', tail(F('3.455')), F('0.07'))


def part_Delta():
    # Case I. The first logarithm decreases in zeta and w, log coth decreases in its argument.
    d1 = lambda z, w: log(1 + (sin(F(3, 2) * z) / sinh(w * z)) ** 2) / 2
    n, m = 60, None
    for j in range(60):
        w0, w1 = F(1, 2) + F(j, 40), F(1, 2) + F(j + 1, 40)
        zmax = min(F('1.02'), F('2.02') / w0 - 1)
        i = 0
        while F(i, n) < zmax:
            v = lo(d1(F(i + 1, n), w1) - lcoth(w0 * (1 + F(i, n))))
            m = v if m is None else min(m, v)
            i += 1
    less('Case I terms >= 0.18 for 1/2 <= w <= 2', F('0.18'), m)
    m = min(lo(d1(F(i + 1, 400), F(1, 2)) - lcoth(F(1, 2) * (1 + F(i, 400)))) for i in range(408))
    less('Case I terms >= 0.37 for w = 1/2, zeta <= 1.02', F('0.37'), m)
    less('0.284 + 2.05/24 <= 0.37', F('0.284') + F('2.05') / 24, F('0.37'))
    A = 80
    f = sqrt(X(F('0.82') * A) / (2 * pi))  # 1/M <= f B
    tot = X(F(A * A + 5 * A + 2, A)) * pi * f * exp(-F('0.18') * A) + f * exp(-F('0.284') * A)
    less('Case I, theta <= pi/(2A+3) and the two segments: total <= 0.001', tot, F('0.001'))

    # Case II, the first logarithm decreases in beta < 2 pi.
    def delta(w0, p2):
        bmax = min(F('3.15'), p2 * (1 + F(3, 160)))
        return min(lo(log(1 + (sin(bmax * (i + 1) / 120) / sinh(bmax * (i + 1) / 120)) ** 2) / 2
                      - lcoth(w0 + bmax * i / 120)) for i in range(60))

    less('pi < 3.15', pi, F('3.15'))
    dmin = delta(F(7, 4), F(1, 2))
    worst = hi(2 * pi * X(F(A + 7, 4)) * sqrt(X(A) / (2 * pi)) * exp(-A * dmin))
    print('   p <= 1/2: delta >= %.4f, contribution <= %.2e' % (dmin, worst))
    for j in range(10, 63):  # p in [j/20, (j+1)/20], up to 3.15
        d = delta(max(F(1), 2 - F(j + 1, 40)), F(j + 1, 20))
        dmin, worst = min(dmin, d), max(worst, hi(2 * pi * X(F(20, j)) * sqrt(X(A) / (2 * pi)) * exp(-A * d)))
    less('Case II: delta(p) >= 0.0735', F('0.0735'), dmin)
    less('Case II, theta <= pi/(2A+3): contribution <= 0.04', worst, F('0.04'))


def part_outerB():
    A, N, s = 80, 82, F(1, 80)
    # auxiliary constants
    m = F(0)
    for i in range(3000, 6300):
        t0, t1 = F(i, 1000), F(i + 1, 1000)
        box = iv.mpf([X(t0).a, X(t1).b])
        m = max(m, hi(-iv.sin(box) / box))
    less('-sin(Y)/Y <= 0.2173 on [3, 6.3]', m, F('0.2173'))
    c = F('0.2173')
    less('6.3 > 2 pi', 2 * pi, F('6.3'))
    less('1/(3 pi) < 0.2173', 1 / (3 * pi), c)
    less('k = 2: 0.2173 cosh(2s) pi/2 <= 0.3423', X(c) * cosh(2 * s) * pi / 2, F('0.3423'))
    less('k = 1: 0.2173 cosh(s) (pi/8)/sin(pi/8) <= 0.2231', X(c) * cosh(s) * (pi / 8) / iv.sin(pi / 8), F('0.2231'))
    less('k = 3: 0.2173 cosh(3s) (3pi/8)/sin(3pi/8) <= 0.2774',
         X(c) * cosh(3 * s) * (3 * pi / 8) / iv.sin(3 * pi / 8), F('0.2774'))
    less('0.6366 <= 2/pi', F('0.6366'), 2 / pi)
    less('0.9995 <= r/sinh r at r = 0.05', F('0.9995'), X(F(1, 20)) / sinh(F(1, 20)))
    less('4 pi/(2N) <= 0.0771', 4 * pi / 164, F('0.0771'))
    less('sinh r/r <= 1.0005 at r = 0.05', sinh(F(1, 20)) / X(F(1, 20)), F('1.0005'))
    less('0.999 <= sin r/r at r = 0.0771', F('0.999'), sin(F('0.0771')) / X(F('0.0771')))
    less('cosh(0.05)/0.999^2 <= 1.004', cosh(F(1, 20)) / X(F('0.999')) ** 2, F('1.004'))
    less('1.0005 * 3.13 <= 0.999 pi', F('1.0005') * F('3.13'), X(F('0.999')) * pi)
    less('1.0005 * 1.5 <= 0.999 pi/2', F('1.0005') * F(3, 2), X(F('0.999')) * pi / 2)
    e5 = sum(hi(X(F(2, k)) * exp(-k)) for k in range(5, 61, 2)) + hi(exp(-61))
    less('sum_{k>=5 odd} (2/k)e^{-k} <= 0.003', e5, F('0.003'))
    Uk = lambda k, x: sinh(k * s) / x ** 2 + cosh(k * s) / (2 * x)  # bound for U_k(delta), x = sin(delta)
    less('sum_k U_k(k/5)/k <= 4.1', sum(hi(Uk(k, sin(F(k, 5)))) / k for k in range(1, 5)), F('4.1'))
    less('U_1(pi/8) <= 1.4', Uk(1, iv.sin(pi / 8)), F('1.4'))
    less('cosh(s)/(2 sin(pi/8)) <= 1.4', cosh(s) / (2 * iv.sin(pi / 8)), F('1.4'))
    less('U_2(pi/4) <= 0.76', Uk(2, iv.sin(pi / 4)), F('0.76'))
    less('sqrt(2 pi 0.82) <= 2.28', sqrt(2 * pi * X(F('0.82'))), F('2.28'))
    less('4 sqrt(2 pi 0.82) <= 9.1', 4 * sqrt(2 * pi * X(F('0.82'))), F('9.1'))
    less('2 sqrt(2 pi) <= 5.02', 2 * sqrt(2 * pi), F('5.02'))
    less('pi^2/6 <= 1.645', pi ** 2 / 6, F('1.645'))
    less('0.4878 <= 80/164', F('0.4878'), F(80, 164))

    # nu <= 3.13, cells [n0, n1]
    G = lambda x: (1 - exp(-x)) / X(x)
    c1, U1 = F('0.9995'), F('1.004')

    def zones(n0, n1, wmin):
        a = [None] + [1 - 2 * hi(exp(-2 * k * wmin)) if k % 2 else F(1) for k in range(1, 5)]  # increasing in w
        gl = [None] + [c1 * lo(G(k * n1)) for k in range(1, 5)]
        gu = lambda k: hi(G(k * n0)) if n0 > 0 else F(1)
        E = [None] + [hi(exp(-k * n0)) for k in range(1, 5)]

        def U(k, rho):
            r0, r1 = lo(rho), hi(rho)
            return hi(X(U1 * (n1 * (1 + E[k]) + r1 * E[k]) / (k * (n0 ** 2 + r0 ** 2))))

        e0, e3 = F('0.003') * gu(5), F(2, 3) * hi(exp(-6 * wmin)) * gu(3)
        full = sum(a[k] * gl[k] / k for k in range(1, 5)) - e0
        z = {'1a': (full - sum(U(k, pi) / k for k in range(1, 5)), F(2)),
             '1b': (full, F('12.44')),
             '2': (a[1] * gl[1] + (gl[2] - F('0.3423') * E[2]) / 2 - e3 - e0, F('7.8')),
             '3a': ((a[1] + F('0.6366')) * gl[1] - e3 - e0, F(4))}
        if n1 <= F(3, 2):
            # N gl[1] > 2, so N a_1 gl[1] - 2 a_1 increases with a_1 and may be evaluated at w = wmin
            assert N * gl[1] > 2
            z['3b'] = (a[1] * gl[1] - F('0.2231') * E[1] + (gl[2] - U(2, pi / 2)) / 2
                       + (a[3] * gl[3] - F('0.2774') * E[3]) / 3 + (gl[4] - U(4, pi / 2)) / 4 - e0, 2 * a[1] + F('6.34'))
        else:
            z['3b'] = (a[1] * gl[1] - F('0.2231') * E[1] - e3 - e0, F(4))
        return z

    def run(name, end, wfun, pref, cost, target):
        cells = [(end * j / 200, end * (j + 1) / 200) for j in range(200)]
        worst, minl = None, None
        for n0, n1 in cells:
            inv = F(A + 4) if n0 == 0 else min(F(A + 4), 1 / n0)
            lp = hi(log(pref * N * inv) + log(A) / 2)
            for key, (l, off) in zones(n0, n1, wfun(n0)).items():
                l -= cost(n1)
                net = l * N - off - lp
                worst = (net, key, n0) if worst is None or net < worst[0] else worst
                minl = l if minl is None else min(minl, l)
        print('   %s: worst zone %s, nu near %.3f' % (name, worst[1], worst[2]))
        less('%s: exponent >= %s' % (name, target), F(target), worst[0])
        less('%s: bracket minus Gamma/N >= 0.15' % name, F('0.15'), minl)

    run('Case I, s > sigma', F('1.025'), lambda n: F(1, 2), F('2.28'), lambda n: (F('1.05') + n) / 24, '3.1')
    run('Case I, s = sigma', F('2.05'), lambda n: max(F(1, 2), F('0.4878') * n), F('9.1'), lambda n: F(0), '3.1')
    run('Case II, nu <= 3.13', F('3.13'), lambda n: max(F(1), F('0.4878') * n), F('5.02'), lambda n: F(0), '4.6')
    less('slope of the prefactor < 0.04', F(1, 2 * A) + F(1, N) + F(1, A + 4), F('0.04'))
    less('e^{-3.1} <= 0.05', exp(-F('3.1')), F('0.05'))
    less('e^{-4.6} <= 0.011', exp(-F('4.6')), F('0.011'))

    # nu >= 3.13 (Case II). The brackets increase in nu.
    nu, b = F('3.13'), F('0.9756')
    a = [None, 1 - 2 * hi(exp(-b * nu)), F(1), 1 - 2 * hi(exp(-3 * b * nu)), F(1)]
    en, el = [None] + [hi(exp(-k * nu)) for k in range(1, 5)], F('0.003') / 5
    full = sum(c1 * a[k] * (1 - en[k]) / k ** 2 for k in range(1, 5)) - el
    br = {'1a': (full - sum(F('0.501') * (1 + 2 * en[k]) / k ** 2 for k in range(1, 5)), F(2)),
          '1b': (full, F('12.44')),
          '2, 3a, 3b': (c1 * a[1] * (1 - en[1]) - F('0.2231') * nu * en[1] - F(2, 9) * (1 - a[3]) - el, F('7.8'))}
    # sinh^2(r) + sin^2(r) >= 2 r^2 (1 - 10^-5) and sinh(r)/r, cosh(r) at r = 0.05
    r = F(1, 20)
    less('0.501: first term', sinh(r) / X(r) / X(1 - F(1, 10 ** 5)), F('1.002'))
    less('0.501: second term', X(r) * cosh(r) / sinh(r), F('1.002'))
    less('sinh^2 r + sin^2 r >= 2r^2(1-10^-5), r = 0.05', 2 * r * r * (1 - F(1, 10 ** 5)), sinh(r) ** 2 + sin(r) ** 2)
    pref = hi(log(2 * pi * X(F('1.645'))) / 2 + log(80) * 3 / 2)
    for key, (l, off) in br.items():
        less('nu >= 3.13, zone %s: exponent >= 11' % key, F(11), 40 * l - off - pref)
        less('nu >= 3.13, zone %s: l/2 > 1.5 s (exponent grows as s decreases)' % key, F(3, 2) * s, l / 2)


def part_Phi():
    # vartheta = int_{1/6}^{5/6} log(2 sin pi r) dr = (1/pi) sum sin(n pi/3)/n^2
    sg = [0, 1, 1, 0, -1, -1]
    tot = X(0)
    for n in range(1, 3001):
        if sg[n % 6]:
            tot += X(F(sg[n % 6], n * n))
    # after 3000 = 6*500 terms the remainder is between 0 and 2/3001^2
    th = hi(X(hi(tot) + F(2, 3001 ** 2)) * sqrt(3) / (2 * pi))
    less('vartheta < 0.32310', th, F('0.32310'))
    less('1.5 vartheta <= 0.4847', th * 3 / 2, F('0.4847'))
    e = F('0.4847')
    less('4 sqrt2 e^{0.4847}/(1-e^{-0.9694}) <= 14.9', 4 * sqrt(2) * exp(e) / (1 - exp(-2 * e)), F('14.9'))
    less('6 vartheta + 2a/3 and 2 vartheta a + 2 are at most 2a/3 + 2 (first)', 6 * th, F(2))
    less('6 vartheta + 2a/3 and 2 vartheta a + 2 are at most 2a/3 + 2 (second)', 2 * th, F(2, 3))
    less('0.7 <= sqrt(a/(2a+1/2)) for a >= 13', F('0.7'), sqrt(F(13) / (26 + F(1, 2))))

    def bound(a):  # right side of Lemma 8.1
        return hi(X(F((2 * a + 1) ** 2) / (F('0.7') * 4 ** a))
                  * (X(F(2 * a, 3)) * exp(F(2 * a, 3) + 2) + X(F('14.9') / a) * exp(F('0.9694') * a)))

    less('Phi/c <= 0.39 at a = 25', bound(25), F('0.39'))
    less('the bound decreases for a >= 25', exp(F('0.9694')) / 4 * X(F(53, 51) ** 2 * F(26, 25)), F(1))
    a, val = 81, bound(81)
    less('Phi/c <= 2e-11 at a = 81', val, F(2, 10 ** 11))
    need = lo(X(F('0.65') / (a * a + 4 * a)) / sqrt(a))
    less('(8.1) is at least 1e-5 c at a = 81', F(1, 10 ** 5), need)
    less('2 Phi < y(AB-t) at a = 81', 2 * val, need)
    less('constant 0.65 in (8.1)', F('0.65'),
         X(3 * F('0.39') * F(3, 2)) / sqrt(2 * pi) * exp(-F(1, 40)))
    less('M >= 1.5 sqrt(2 pi)/(S sqrt A), Case I', F(9, 4) * F('0.4') * (1 + F(4, 160)) / 1, F(1))
    r = F(82, 81)
    less('the bound for Phi/c times (a^2+4a) sqrt(a) decreases', exp(F('0.9694')) / 4 * X(F(165, 163) ** 2 * r ** 4), F(1))


PARTS = {'I': part_I, 'II': part_II, 'Delta': part_Delta, 'outerB': part_outerB, 'Phi': part_Phi}
if __name__ == '__main__':
    for name in sys.argv[1:] or list(PARTS):
        print('== ' + name)
        PARTS[name]()
    good = bool(results) and all(results)
    print('ALL OK' if good else 'FAILED')
    sys.exit(0 if good else 1)
