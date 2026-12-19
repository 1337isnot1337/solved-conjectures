"""Exact certificates for BINARY.md. Run with Python 3.10+ without -O."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import comb
from pathlib import Path

HERE = Path(__file__).parent
D = 11461338071040
CA = {0: -5999413449981952, 10: 10066643910656, 12: 11359215943680,
      80: 11796480, 84: 2335965184, 88: 11379213860864, 90: 10752437780480}
CB = [-90696869609472, 70653462577152, -37719455694848, 26890960764928,
      -12267434016768, 11596804390912, -4826002096128, 3778696183808,
      10529698086912, 13175844896768, 11064079450112, 11893953363968,
      11545071583232, 240076259328, 0, 37869518848, 45466550272,
      32413155328, 5599559680, 1990164480, 8425111552, 3770155008,
      674693120, 0, 726302720, 274300928]
CS = [162608614, 672053382, -31308422, -160973670, 4908620, 33416812,
      -410412, -5837260, 2235, 761915, 13253, -67035]
LOW_A = (8, 10, 12, 88, 90)
LOW_B = range(8, 13)


def data(file):
    return [list(map(int, row.split())) for row in (HERE / file).read_text().splitlines()]


@cache
def k(t, w):
    return sum((-1)**h * comb(w, h) * comb(99-w, t-h) for h in range(t+1))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def dual():
    # Verify the identity on every coordinate not already zero.
    for w in [0, *range(8, 92, 2)]:
        z = [k(t, w) for t in range(26)]
        lhs = D * ((w in LOW_A) * 2**54 + sum(z[t] for t in LOW_B))
        rhs = CA.get(w, 0)*2**54 + dot(CB, z) - (-1)**(w//2)*2**27*dot(CS, z)
        assert lhs == rhs
    assert all(v >= 0 or i == 0 for i, v in CA.items()) and min(CB[8:]) >= 0
    for i, c in zip(LOW_A, (1000, 122, 9, 8, 62)):
        assert c*D >= 1000*(D-CA.get(i, 0))
    for i, c in zip(LOW_B, (82, 0, 35, 0, 0)):
        assert c*D >= 1000*(D-CB[i])

    rows = data("edge_counts.txt")
    assert len(rows) == 12
    for i, row in enumerate(rows):
        assert min(row) >= 0 and sum(row) == comb(99, i)
    s = [sum((-1)**(i+j)*v for j, v in enumerate(row)) for i, row in enumerate(rows)]
    assert rows[6][9] == 0 and s[:7] == signed(0)
    rhs = Q(CA[0]+CB[0]+dot(CS, s), D)
    assert rhs == Q(7686097813, 23318152)
    t = rhs + Q(99*CB[15] + 693*CB[24], D)
    assert t == Q(1479759493, 4484260) and 329 < t < 330

    # Rank 36 with the displayed prism-free deck.
    a = 343*(68*462+3*73920)-32002243-4079299
    b = 343*(68*3+3*64)
    assert (a, b) == (50757826, 135828)
    h = min(Q(CB[i], 2*D*v) for i, v in [(16, 17150), (18, 4459), (20, 637)])
    assert 0 < b*h < 1 and 1-b*h > Q(122, 1000)
    y = (t+a*h)/(1-b*h)
    assert y == Q(116393852149, 347169570) and 335 < y < 336
    print("signed input", s)
    print("dual lower bounds", t, y)


def octads():
    # At a matched pair of the same sign there is one external label,
    # at any other pair there are two. Reverse endpoints are not counted.
    frequencies = Counter()
    for n in product((-1, 1), repeat=8):
        if abs(sum(n)) not in (0, 6):
            continue
        d = sum(n)//6
        p = [(3*n[i]-n[i^1])//2 for i in range(8)]
        for i, j in combinations(range(8), 2):
            p += [-(n[i]+n[j])//2] * (1 if i^1 == j else 2)
        p += [0]*39
        assert len(p) == 99 and sum(p) == -33*d
        norm9 = sum((3*t+d)**2 for t in p)
        assert norm9 % 63 == 0
        frequencies[norm9//63, abs(d)] += 1
        if norm9 == 63*4:
            assert Counter(p) == Counter({1: 14, -1: 14, 0: 71})
        if norm9 == 63*6:
            if d:
                assert Counter(t*d for t in p) == Counter({2: 1, 1: 6, -2: 1, -1: 39, 0: 52})
            else:
                assert all(abs(t) < 2 for t in p[8:]) and sum(abs(t) == 2 for t in p[:8]) == 4
    assert frequencies == Counter({(4, 0): 6, (6, 0): 48, (8, 0): 16, (6, 1): 16})
    print("octad signing counts", sorted(frequencies.items()))


def signed(p):
    return [1, -99, 3465, -56595, 462924, -1821204, 2734116-512*p]


def three(z, count, total, squares):
    """Try all distributions supported on at most three entries."""
    for i, j, k0 in combinations(z, 3):
        x, u = divmod(squares-(j+k0)*total+j*k0*count, (j-i)*(k0-i))
        y, v = divmod(squares-(i+k0)*total+i*k0*count, (i-j)*(k0-j))
        if not u and not v and min(x, y, count-x-y) >= 0:
            return {i: x, j: y, k0: count-x-y}


def profile(im, w):
    """One pair of histograms for each word. im=1 for image, 0 for kernel."""
    if im and w == 14:
        return {1: 14}, {14: 1, 2: 84}
    if im and w == 90:
        return {13: 90}, {10: 9}
    if not im and w == 15:
        return {14: 1, 2: 14}, {2: 84}
    if not im and w > 49:
        a, b = profile(0, 99-w)
        return {14-j: x for j, x in b.items()}, {14-j: x for j, x in a.items()}
    if w == 0:
        return {}, {0: 99}
    z = [[j for j in range(15) if j % 2 == im*m and 0 <= w-j-m <= 84]
         for m in (0, 1)]
    for m in (1, 0):
        size = w if m else 99-w
        for i, j in combinations(z[m], 2):
            for x in range(size+1):
                row = {i: x, j: size-x}
                s = i*x+j*(size-x)
                e = s if m else 14*w-s
                if (e-(3*w+w*w if im else 6*w*w-4*w)) % 8:
                    continue
                q = 12*w+2*w*w-e-i*i*x-j*j*(size-x)
                other = three(z[1-m], 99-size, 14*w-s, q)
                if other is not None:
                    return (row, other) if m else (other, row)
    raise ArithmeticError((im, w))


def splits(im, w):
    inside, outside = profile(im, w)
    s, t, e = 0, 0, 0
    for m, r in enumerate((outside, inside)):
        assert min(r.values(), default=0) >= 0 and sum(r.values()) == (w if m else 99-w)
        for j, x in r.items():
            assert 0 <= j <= 14 and 0 <= w-j-m <= 84 and j % 2 == im*m
            s += j*x
            t += j*j*x
            e += m*j*x
    assert s == 14*w and t+e == 12*w+2*w*w
    assert (e-(3*w+w*w if im else 6*w*w-4*w)) % 8 == 0


def transform(u, d):
    out = []
    for t in range(100):
        n, r = divmod(sum(k(t, w)*x for w, x in enumerate(u)), 2**d)
        assert r == 0
        out.append(n)
    return out


def witnesses():
    vectors = data("enumerator.txt")
    assert len(vectors) == 3 and all(len(v) == 50 for v in vectors)
    # Integer transforms on the three generators. Nonnegativity at corners.
    for v in vectors:
        a = [0]*100
        a[::2] = v
        b = transform(a, 54)
        assert transform(b, 45) == a
        transform([(-1)**(w//2+1)*x for w, x in enumerate(a)], 27)
    active = set()
    for p, g in product((0, 1386), (0, 66)):
        a = [0]*100
        a[::2] = [x+p*y+g*z for x, y, z in zip(*vectors)]
        b = transform(a, 54)
        assert min(a+b) >= 0 and sum(a) == 2**54 and sum(b) == 2**45
        assert a[0] == b[0] == 1 and b == b[::-1]
        assert not any(a[1:14]+b[1:15]+a[91:]) and a[90] == g
        assert a[14] == b[15] == 99
        for e, lows in [
            (a, {24: 4158, 26: 693, 30: 70686, 32: 41580, 34: 36036, 36: 8547}),
            (b, {24: 693, 26: 4158, 31: 41580, 33: 79002, 35: 8316, 37: 27720, 39: 231}),
        ]:
            assert all(e[j] >= x for j, x in lows.items())
        s = transform([(-1)**(w//2+1)*x for w, x in enumerate(a)], 27)
        assert s[:7] == signed(p) and all(abs(x) <= comb(99, t) for t, x in enumerate(s))
        assert sum((-1)**(w//2)*b[w] for w in range(0, 100, 2)) == 2**22
        active.update((im, w) for im, code in enumerate((b, a)) for w, x in enumerate(code) if x)
    for im, w in sorted(active):
        splits(im, w)
    print("three generators, four corners and", len(active), "split profiles passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    octads()
    dual()
    witnesses()
