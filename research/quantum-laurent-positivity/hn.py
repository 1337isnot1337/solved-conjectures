"""Exact local two-alphabet calculations for crossings of two sign twists.

The packing base exceeds every recovered semistable and multiple-cover
coefficient. Intermediate signed operations are ring operations modulo a
power of this base, so only the proved nonnegative series are unpacked.
"""
from math import comb, gcd
from functools import cache

try:
    from gmpy2 import mpz as bigint
except ImportError:
    bigint = int

ONE = bigint(1)


def primitive(a, b, k, p, whole=False):
    """Return (1-Q**p)H_(a,b) through the required degree in Q=v^(-2).

    The two input alphabets in this normalization are (1,Q) and (1,Q,Q**2).
    Both are sign twists. The optional full computation also checks symmetry.
    """
    assert min(a, b, k, p) >= 1
    n = gcd(a, b)
    u, v = a // n, b // n
    c = k*u*v
    top = p*(k*a*b-a-b+1) + a+2*b
    assert top >= 0
    h = top+2 if whole else (top+2)//2
    # H_m <= S_m <= R_m by the graded character decompositions.
    # We unpack m H_m. The raw polynomial ring tensored with the colors
    # has at most this many dimensions through degree h.
    bits = (n * comb(h+a+b, a+b) * 2**a * 3**b).bit_length()

    def trunc(x, degree):
        if degree < 0:
            return 0
        return x & ((ONE << ((degree+1)*bits))-1)

    def unpack(x):
        mask = (ONE << bits) - 1
        return [int((x >> (bits*j)) & mask) for j in range(h+1)]

    def pack(values, stretch=1):
        return sum(x << (bits*j*stretch) for j, x in enumerate(values)
                   if j*stretch <= h and x)

    def shift(x, s):
        return trunc(x << (bits*s), h) if s <= h else 0

    def color(count, length):
        # Coefficients of prod_{color, j>=0}(1+u Q^(color+pj)),
        # using a translated product of inverse q-factorials.
        base = [ONE]
        for j in range(1, count+1):
            step = bits*p*j
            factor = ((ONE << (step*(h//(p*j)+1)))-1)//((ONE << step)-1)
            base.append(trunc(base[-1]*factor, h))
        out = [ONE] + [0]*count
        for z in range(length):
            values = [shift(x, i*z+p*i*(i-1)//2) for i, x in enumerate(base)]
            out = [trunc(sum(values[j]*out[i-j] for j in range(i+1)), h)
                   for i in range(count+1)]
        return out

    xs, ys = color(a, 2), color(b, 3)

    @cache
    def raw(i, j):
        z = trunc(xs[i]*ys[j], h)
        if not z:
            return h+1, 0
        low = int((z & -z).bit_length()-1)//bits
        return low, z >> (bits*low)

    def semistable(m):
        # Invert the decreasing-slope filtration by strict-prefix cuts.
        pts = [(0, 0)] + [(i, j) for i in range(1, m*u+1)
                         for j in range(m*v+1) if i*v > j*u] + [(m*u, m*v)]
        edges = [[] for _ in pts]
        lo = [0] + [h+1]*(len(pts)-1)
        hi = [-1]*(len(pts)-1) + [h]
        for right in range(1, len(pts)):
            i, j = pts[right]
            for left in range(right):
                x, y = pts[left]
                if y > j or lo[left] > h:
                    continue
                val, coeff = raw(i-x, j-y)
                cost = val + p*k*x*(j-y)
                if lo[left]+cost <= h:
                    edges[right].append((left, cost, coeff))
                    lo[right] = min(lo[right], lo[left]+cost)
        if lo[-1] > h:
            return 0
        for right in range(len(pts)-1, 0, -1):
            for left, cost, _ in edges[right]:
                hi[left] = max(hi[left], hi[right]-cost)
        vals = [-1] + [0]*(len(pts)-1)
        for right in range(1, len(pts)):
            z = 0
            cap = hi[right]-lo[right]
            if cap < 0:
                continue
            for left, cost, coeff in edges[right]:
                skip = cost+lo[left]-lo[right]
                if cap < skip or not vals[left]:
                    continue
                z -= (trunc(vals[left], cap-skip) *
                      trunc(coeff, cap-skip)) << (bits*skip)
            vals[right] = trunc(z, cap)
        return shift(vals[-1], lo[-1])

    stack = [1] + [semistable(j) for j in range(1, n+1)]
    log = [0]
    atoms = [[]]
    for m in range(1, n+1):
        r = trunc(m*stack[m] - sum(shift(log[j]*stack[m-j], p*c*j*(m-j))
                                    for j in range(1, m)), h)
        log.append(r)
        for j in range(1, m):
            if m % j:
                continue
            l = m//j
            sign = (-1)**((l-1)*(c*j*j+(u+v)*j))
            r -= sign * j * shift(pack(atoms[j], l), p*c*m*(m-j)//2)
        values = unpack(trunc(r, h))
        assert all(x % m == 0 for x in values)
        atoms.append([x//m for x in values])
        assert all(x <= y for x, y in zip(atoms[m], unpack(stack[m])))
    out = [x - (atoms[n][j-p] if j >= p else 0)
           for j, x in enumerate(atoms[n])]
    assert min(out) >= 0
    if whole:
        assert out[top+1:] == [0, 0] and out[:top+1] == out[:top+1][::-1]
    return out


def check(a, b, k, p, whole=False):
    w = primitive(a, b, k, p, whole)
    rw = [x - (w[j-1] if j >= 1 else 0) + (w[j-2] if j >= 2 else 0)
          for j, x in enumerate(w)]
    assert min(rw) >= 0, (a, b, k, p, rw)
    if whole:
        assert rw == rw[::-1]
    return rw


if __name__ == "__main__":
    for p in (2, 3):
        for k in (1, 2, 3):
            for a, b in ((1, 1), (2, 3), (4, 6), (6, 6), (8, 9)):
                r = check(a, b, k, p, whole=True)
                assert r[:(len(r)+1)//2] == check(a, b, k, p)
                print((a, b, k, p), len(r), sum(r), max(r), flush=True)
