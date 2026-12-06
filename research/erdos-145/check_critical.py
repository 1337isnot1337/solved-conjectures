"""Exact diagnostics for the #145 critical determinant draft; not a proof."""
from fractions import Fraction as Q
from itertools import product
from random import Random


def check_exponent_region():
    low, high = Q(15, 4), Q(83, 22)
    for i in range(2001):
        g = low + (high - low) * Q(i, 2001)
        a, b = (2*g - 4)/3, 2*g - 3
        m = (14-7*a)/(a+b)-1
        assert m == (83-22*g)/(3*(a+b)) > 0
        k = min(Q(1, 10**6), m/64)
        hl, hu = (1-2*k)/(a+b), (1+16*k)/(15-8*a)
        pl, pu = (15*hl-1)/8-k, a*hu+k
        assert Q('0.174') < hl < hu < Q('0.181')
        assert Q('0.201') < pl < pu < Q('0.215')
        assert m-(9+2*m)*k > 15*k
        for h, p in product((hl, hu), (pl, pu)):
            assert 5*(-h+k) < h-1 < 4*(-h+k)
            assert h+3*p < 1 < 5*p
            assert Q('0.206') <= min(6*p-1, 2*p-h)
            assert p-h+k < Q('0.206')/4
            assert (5*p-1)/3 > max(0, (h+4*p-1)/4)
            assert -5*h/6 + 2*(a*h+k)/3 < 0
            assert (a-Q(3,4))*h + k-Q(1,4) < 0
    return 2001


def val(coeffs, t):
    s = 0
    for c in reversed(coeffs):
        s = s*t+c
    return s


def check_root_classes():
    rng = Random(145)
    count = 0
    for p, e in [(2,e) for e in range(1,9)] + [(3,e) for e in range(1,6)] + [(5,e) for e in range(1,4)]:
        d = p**e
        for j in range(1,5):
            for _ in range(80):
                c = [rng.randrange(-2*d,2*d+1) for _ in range(j+1)]
                if all(x % p == 0 for x in c):
                    c[0] += 1
                m = p**((e+j-1)//j)
                classes = {t % m for t in range(d) if val(c,t) % d == 0}
                assert len(classes) <= j
                count += 1
    return count


def check_resultant():
    rng = Random(14522)
    count = 0
    for _ in range(1000):
        b = rng.randrange(-50,51)
        c = rng.choice([x for x in range(-50,51) if x])
        a = [rng.randrange(-100,101) for _ in range(5)]
        n = sum(y*(-b)**i*c**(4-i) for i,y in enumerate(a))
        for d in range(-12,13):
            l = b+c*d
            if l:
                assert (c**4*val(a,d)-n) % l == 0
                count += 1
    return count


if __name__ == '__main__':
    print('moment exponents:', check_exponent_region())
    print('prime-power root class checks:', check_root_classes())
    print('linear resultant congruences:', check_resultant())
