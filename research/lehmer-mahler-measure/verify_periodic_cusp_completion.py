#!/usr/bin/env python3
"""Exact controls for periodic-cusp-completion.md; standard library only.

The tree search has no period cutoff; termination requires the companion
notes' periodicity hypotheses. Optional resource guards raise rather than
report an unfinished search as exhaustive; the controls use them.
Below half displacement, a second algorithm uses the proved odd period bound.
The written arguments prove completeness and termination, not these checks.
"""
from collections import Counter
from dataclasses import dataclass, field
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm
from time import perf_counter


def integer(x):
    return F(x).denominator == 1


def alphabet(residue, bound):
    residue, bound = F(residue), F(bound)
    # ceil(-bound-residue), written separately to avoid float conversion.
    lo = -((bound + residue).numerator // (bound + residue).denominator)
    hi = (bound - residue).numerator // (bound - residue).denominator
    return tuple(residue + k for k in range(lo, hi + 1))


def psd(matrix):
    """Exact symmetric PSD test by positive-pivot Schur complements."""
    a = [[F(x) for x in row] for row in matrix]
    n = len(a)
    assert all(len(row) == n for row in a)
    assert all(a[i][j] == a[j][i] for i in range(n) for j in range(n))
    while a:
        if any(a[i][i] < 0 for i in range(len(a))):
            return False
        for i in range(len(a)):
            if a[i][i] == 0 and any(a[i][j] for j in range(len(a))):
                return False
        pivots = [i for i in range(len(a)) if a[i][i] > 0]
        if not pivots:
            return True
        p = pivots[0]
        keep = [i for i in range(len(a)) if i != p]
        a = [[a[i][j] - a[i][p] * a[p][j] / a[p][p]
              for j in keep] for i in keep]
    return True


def toeplitz(prefix):
    return [[prefix[abs(i - j)] for j in range(len(prefix))]
            for i in range(len(prefix))]


def circulant(seq):
    return [[seq[(j - i) % len(seq)] for j in range(len(seq))]
            for i in range(len(seq))]


def laplacian(seq):
    n = len(seq)
    return tuple(2 * seq[j] - seq[(j - 1) % n] - seq[(j + 1) % n]
                 for j in range(n))


def validate(r, h, delta):
    r, h, delta = tuple(map(F, r)), F(h), F(delta)
    assert r and all(integer(r[j] - r[-j % len(r)]) for j in range(len(r)))
    # Choose literally symmetric representatives without changing the data.
    r = tuple(x % 1 for x in r)
    assert h >= 0 and 0 <= delta < 1
    return r, h, delta


def local_compatible(r, h, delta):
    return integer(h - r[0]) and integer(delta - r[0] + r[1 % len(r)])


def minimal_period(c):
    return next(p for p in range(1, len(c) + 1)
                if len(c) % p == 0 and all(c[j] == c[j % p] for j in range(len(c))))


def period_certificate(c, r, h, delta):
    p, n = len(c), len(r)
    assert c[0] == h
    if delta is not None:
        assert c[0] - c[1 % p] == delta
    assert all(c[j] == c[-j % p] for j in range(p))
    assert psd(circulant(c))
    assert all(integer(c[j % p] - r[j % n]) for j in range(lcm(p, n)))
    assert minimal_period(c) == p
    return True


@dataclass
class SearchStats:
    initial_rejects: int = 0
    tested_prefixes: int = 0
    psd_rejects: int = 0
    residue_period_rejects: int = 0
    max_depth: int = 0
    rejects_by_depth: Counter = field(default_factory=Counter)


def enumerate_completions(r, h, delta=None, *, max_nodes=None, max_depth=None):
    """Close at the first return c_p=c_0; delta=None leaves c_1 free.

    Termination needs the companion proof's periodicity hypotheses. A node
    or depth guard still raises, never reporting partial search as exhaustive.
    """
    if delta is None:
        r, h = tuple(map(F, r)), F(h)
        assert r and h >= 0
        assert all(integer(r[j] - r[-j % len(r)]) for j in range(len(r)))
        r = tuple(x % 1 for x in r)
        compatible = integer(h - r[0])
    else:
        r, h, delta = validate(r, h, delta)
        compatible = local_compatible(r, h, delta)
    if not compatible:
        return set(), SearchStats(initial_rejects=1)
    n = len(r)
    alphabets = [alphabet(x, h) for x in r]
    stack = [(h,)]
    found, stats = set(), SearchStats()
    while stack:
        prefix = stack.pop()
        p = len(prefix)
        if max_depth is not None and p > max_depth:
            raise RuntimeError("Search depth guard: exhaustion not established")
        choices = (h - delta,) if p == 1 and delta is not None else alphabets[p % n]
        for value in choices:
            assert integer(value - r[p % n])
            trial = prefix + (value,)
            stats.tested_prefixes += 1
            stats.max_depth = max(stats.max_depth, p)
            if max_nodes is not None and stats.tested_prefixes > max_nodes:
                raise RuntimeError("Search node guard: exhaustion not established")
            if not psd(toeplitz(trial)):
                stats.psd_rejects += 1
                stats.rejects_by_depth[p] += 1
                continue
            if value == h:
                # Equal Gram vectors at indices 0,p force the wrap symmetry.
                assert all(prefix[j] == prefix[-j % p] for j in range(p))
                assert psd(circulant(prefix))
                assert minimal_period(prefix) == p
                if all(integer(prefix[j % p] - r[j % n]) for j in range(lcm(p, n))):
                    assert period_certificate(prefix, r, h, delta)
                    found.add(prefix)
                else:
                    stats.residue_period_rejects += 1
            else:
                stack.append(trial)
    return found, stats


def fixed_period_candidates(r, h, delta):
    """Exact Laplacian criterion; PSD(b) tests its nonzero Fourier signs."""
    r, h, delta = validate(r, h, delta)
    if not local_compatible(r, h, delta):
        return set()
    n = len(r)
    if n == 1:
        return {(h,)} if delta == 0 else set()
    lr = laplacian(r)
    if not integer(2 * delta - lr[0]):
        return set()
    coordinates = range(1, n // 2 + 1)
    choices = [alphabet(lr[j], 2 * delta) for j in coordinates]
    found = set()
    kernel = tuple(F(-j * (n - j), 2 * n) for j in range(n))
    assert laplacian(kernel) == tuple(F(j == 0) - F(1, n) for j in range(n))
    for values in product(*choices):
        b = [F(0)] * n
        b[0] = 2 * delta
        for j, value in zip(coordinates, values):
            b[j] = b[-j % n] = value
        if sum(b) or not psd(circulant(b)):
            continue
        z = [b[j] - lr[j] for j in range(n)]
        assert all(integer(x) for x in z) and not sum(z)
        assert integer(z[0] / 2)
        assert integer(sum(j * z[j] for j in range(n)) / n)
        g = tuple(sum(kernel[(j - k) % n] * b[k] for k in range(n))
                  for j in range(n))
        mu = sum(kernel[j] * b[j] for j in range(n))
        assert sum(g) == 0 and g[0] == mu and laplacian(g) == tuple(b)
        if mu > h:
            continue
        c = tuple(h + x - mu for x in g)
        assert all(integer(c[j] - r[j]) for j in range(n))
        assert c[0] - c[1] == delta and psd(circulant(c))
        found.add(c)
    return found


def direct_period_candidates(r, h, delta):
    r, h, delta = validate(r, h, delta)
    if not local_compatible(r, h, delta):
        return set()
    n = len(r)
    coordinates = range(1, n // 2 + 1)
    found = set()
    for values in product(*(alphabet(r[j], h) for j in coordinates)):
        c = [h] * n
        for j, value in zip(coordinates, values):
            c[j] = c[-j % n] = value
        if c[0] - c[1 % n] == delta and psd(circulant(c)):
            found.add(tuple(c))
    return found


def bounded_period_completions(r, h, delta):
    """All completions for delta<1/2, using the proved odd period bound."""
    r, h, delta = validate(r, h, delta)
    if delta >= F(1, 2):
        raise ValueError("The explicit odd period bound requires delta < 1/2")
    bound = 1 / (1 - 2 * delta)
    limit = 1 if len(r) % 2 else bound.numerator // bound.denominator
    found = set()
    for multiplier in range(1, limit + 1, 2):
        for c in fixed_period_candidates(r * multiplier, h, delta):
            c = c[:minimal_period(c)]
            assert period_certificate(c, r, h, delta)
            found.add(c)
    return found


def check_odd_period_bound():
    """Sharp A-type family; independent tree and bounded-period replays."""
    for m in (3, 5, 7):
        u = tuple(F((-1)**i, 2) - F(1, 2*m) for i in range(m))
        assert sum(u) == 0
        assert all(integer(x - y) for x in u for y in u)

        def shift(x):
            return tuple(-x[(i - 1) % m] for i in range(m))

        w = tuple(x - y for x, y in zip(u, shift(u)))
        assert w == tuple(F(i == 0) - F(1, m) for i in range(m))
        x = u
        c = []
        for _ in range(2*m):
            c.append(sum(a*b for a, b in zip(u, x)))
            x = shift(x)
        c = tuple(c)
        assert x == u
        h, delta = F(m*m - 1, 4*m), F(m - 1, 2*m)
        assert c[0] == h and c[0] - c[1] == delta
        assert 1 / (1 - 2*delta) == m
        r = tuple(x % 1 for x in c[:2])
        assert minimal_period(r) == 2
        assert period_certificate(c, r, h, delta)
        v = tuple(a - b for a, b in zip(u, shift(shift(u))))
        assert v == tuple(F(i == 0) - F(i == 1) for i in range(m))
        b = laplacian(c)
        assert all(b[2*j] == 2*delta - (j != 0) for j in range(m))
        bounded = bounded_period_completions(r, h, delta)
        exhaustive, stats = enumerate_completions(r, h, delta,
                                                max_nodes=100000, max_depth=1000)
        assert c in bounded and bounded == exhaustive
        assert all(len(a) // gcd(len(a), 2) % 2 == 1
                   for a in bounded)
        print("sharp odd multiplier", m, "periods=", sorted(map(len, bounded)),
              "tree_prefixes=", stats.tested_prefixes)
    odd_input = ((0, F(3, 5), F(3, 5)), 1, F(2, 5))
    odd_solutions, _ = enumerate_completions(*odd_input,
                                            max_nodes=100000, max_depth=1000)
    assert bounded_period_completions(*odd_input) == odd_solutions == {
        (F(1), F(3, 5), F(3, 5))}
    endpoint = (F(1, 2), F(0), F(-1, 2), F(0))
    assert period_certificate(endpoint, (F(1, 2), 0), F(1, 2), F(1, 2))
    odd_endpoint = (F(1), F(1, 2), F(-1, 2), F(-1), F(-1, 2), F(1, 2))
    assert period_certificate(odd_endpoint, (0, F(1, 2), F(1, 2)), 1, F(1, 2))
    try:
        bounded_period_completions((F(1, 2), 0), F(1, 2), F(1, 2))
    except ValueError:
        pass
    else:
        raise AssertionError("The strict displacement endpoint was accepted")
    print("odd period bound and strict endpoint controls pass exactly")


def matmul(a, b):
    return [[sum(x * y for x, y in zip(row, column)) for column in zip(*b)]
            for row in a]


def transpose(a):
    return list(map(list, zip(*a)))


def determinant(a):
    a = [list(map(F, row)) for row in a]
    result = F(1)
    for j in range(len(a)):
        p = next((i for i in range(j, len(a)) if a[i][j]), None)
        if p is None:
            return F(0)
        if p != j:
            a[j], a[p] = a[p], a[j]
            result = -result
        result *= a[j][j]
        for i in range(j + 1, len(a)):
            ratio = a[i][j] / a[j][j]
            for k in range(j, len(a)):
                a[i][k] -= ratio * a[j][k]
    return result


def geometry_control():
    c = (F(1, 2), F(-1, 4), F(-1, 4))
    f = [F(-1, 2), F(-3, 4)]
    for _ in range(12):
        f.append(3 * f[-1] - f[-2])
    assert tuple((-x) % 1 for x in f[:3]) == (F(1, 2), F(3, 4), F(3, 4))
    a = [value + c[j % 3] for j, value in enumerate(f)]
    assert all(integer(x) for x in a)
    assert a[:4] == [0, -1, -2, -4]
    # Characteristic polynomial x^4 - 2x^3 - x^2 - 2x + 1.
    assert all(a[j + 4] - 2*a[j + 3] - a[j + 2] - 2*a[j + 1] + a[j] == 0
               for j in range(len(a) - 4))
    gram = [[a[abs(i-j)] for j in range(4)] for i in range(4)]
    shift = [[0, 0, 0, -1], [1, 0, 0, 2], [0, 1, 0, 1], [0, 0, 1, 2]]
    assert matmul(matmul(transpose(shift), gram), shift) == gram
    assert determinant(shift) == 1 and determinant(gram) == -15
    # Ambient direct sum has precisely one negative direction; nonsingularity
    # of this orbit Gram proves its signature is (3,1).
    original = [[0, -1], [1, 3]]
    jform = [[2, 3], [3, 2]]
    assert matmul(matmul(transpose(original), jform), original) == jform
    assert determinant(jform) == -5
    v = [[F(1, 2)], [F(-1, 2)]]
    assert matmul(matmul(transpose(v), jform), v)[0][0] == f[0]
    assert matmul(matmul(matmul(transpose(v), jform), original), v)[0][0] == f[1]
    assert gram[0][0] == 0 and gram[0][1] == -1
    return gram, shift


def polynomial_mod2_rem(a, modulus):
    while a and a.bit_length() >= modulus.bit_length():
        a ^= modulus << (a.bit_length() - modulus.bit_length())
    return a


def polynomial_mod2_square(a, modulus):
    square = sum(1 << (2*j) for j in range(a.bit_length()) if a >> j & 1)
    return polynomial_mod2_rem(square, modulus)


def polynomial_mod2_gcd(a, b):
    while b:
        a, b = b, polynomial_mod2_rem(a, b)
    return a


def companion(coefficients):
    n = len(coefficients) - 1
    assert coefficients[-1] == 1
    matrix = [[0]*n for _ in range(n)]
    for j in range(n - 1):
        matrix[j+1][j] = 1
    for i in range(n):
        matrix[i][-1] = -coefficients[i]
    return matrix


def salem_control():
    # Irreducibility over F2 by Rabin's degree-ten criterion.
    mod2 = sum(1 << j for j in (0, 1, 5, 9, 10))
    powers = [2]
    for _ in range(10):
        powers.append(polynomial_mod2_square(powers[-1], mod2))
    assert powers[10] == 2
    assert polynomial_mod2_gcd(mod2, powers[5] ^ 2) == 1
    assert polynomial_mod2_gcd(mod2, powers[2] ^ 2) == 1
    poly = [1, -1, 0, 0, 0, -1, 0, 0, 0, -1, 1]
    assert sum(poly) == -1 and sum(a * 2**j for j, a in enumerate(poly)) > 0
    f = [F(x,5) for x in (-28,-32,-38,-47,-58,-72,-93,-122,-163,-217)]
    for j in range(15):
        f.append(-sum(poly[i] * f[j+i] for i in range(10)))
    original_gram = [[f[abs(i-j)] for j in range(10)] for i in range(10)]
    original_shift = companion(poly)
    assert matmul(matmul(transpose(original_shift), original_gram), original_shift) == original_gram
    assert determinant(original_gram) == F(-529,5)
    schur = [[original_gram[i][j] - original_gram[i][0]*original_gram[0][j]/original_gram[0][0]
              for j in range(1,10)] for i in range(1,10)]
    assert psd(schur) and determinant(schur) > 0
    # The integral invariant input lattice is 5 Z^10 with Gram 25 J;
    # v=e_0/5 in its basis has precisely the rational correlations f.
    assert all(integer(25*x) for row in original_gram for x in row)
    assert all((-x) % 1 == (F(3,5) if j % 2 == 0 else F(2,5))
               for j, x in enumerate(f))
    c = (F(28,5), F(27,5))
    assert psd(circulant(c)) and c[0]-c[1] == F(1,5)
    a = [x + c[j % 2] for j, x in enumerate(f)]
    assert a[:12] == [0,-1,-2,-4,-6,-9,-13,-19,-27,-38,-53,-73]
    completed_poly = [0]*13
    for j, value in enumerate(poly):
        completed_poly[j] -= value
        completed_poly[j+2] += value
    gram = [[a[abs(i-j)] for j in range(12)] for i in range(12)]
    shift = companion(completed_poly)
    assert matmul(matmul(transpose(shift), gram), shift) == gram
    assert determinant(gram) == -5819
    # Remove the explicit hyperbolic plane on e_0,e_1.
    positive = [[gram[i][j] + gram[i][0]*gram[1][j] + gram[i][1]*gram[0][j]
                 for j in range(2,12)] for i in range(2,12)]
    assert psd(positive) and determinant(positive) > 0
    assert gram[0][0] == 0 and gram[0][1] == -1
    assert all(integer(x) for row in gram for x in row)
    return completed_poly


def polynomial_product(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c

def polynomial_difference(a, b):
    c = [F(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)
         for i in range(max(len(a), len(b)))]
    while len(c) > 1 and c[-1] == 0:
        c.pop()
    return c

def solve_rational(a, b):
    a = [list(map(F, row)) + [F(value)] for row, value in zip(a, b)]
    for j in range(len(a)):
        k = next(i for i in range(j, len(a)) if a[i][j])
        a[j], a[k] = a[k], a[j]
        pivot = a[j][j]
        a[j] = [x/pivot for x in a[j]]
        for i in range(len(a)):
            if i != j:
                factor = a[i][j]
                a[i] = [x-factor*y for x, y in zip(a[i], a[j])]
    return [row[-1] for row in a]


def trace_lift(a):
    n, power, out = len(a)-1, [1], [0]*(2*len(a)-1)
    for i, c in enumerate(a):
        for j, x in enumerate(power):
            out[n-i+j] += c*x
        power = polynomial_product(power, [1, 0, 1])
    return out


def check_causal_interlacers():
    p, P = [2, -4, -1, 1], [1, -1, -1, 0, -1, -1, 1]
    assert trace_lift(p) == P
    ev = lambda a, x: sum(c*x**j for j, c in enumerate(a))
    assert [ev(p, x) for x in (-2, -1, 0, 1, 2, 3)] == [-2, 4, 2, -2, -2, 8]
    assert ev(p, F(5, 2)) == F(11, 8)
    assert sum(P) == -2  # Neither branch assumes P(1) is a unit.
    C = companion(P)
    for a, roots, h, D, N in (
        ([0, -1, 1], (0, 1), F(2), polynomial_product(polynomial_product([1, 1], [1, 0, 1]), [1, -1, 1]), polynomial_product([-2, 2], [1]*5)),
        ([0, -2, 1], (0, 2), F(0), [-1, 0, 0, 0, 1], [1, 0, 0, 0, 1]),
    ):
        b = polynomial_difference(polynomial_product([2, 1], a), p)
        assert (D if h else polynomial_product([-1, 1], D)) == polynomial_product([1, 1], trace_lift(a))
        assert (N if h else polynomial_product([-1, 1], N)) == polynomial_product([-1, 1], trace_lift(b))
        derivative = [j*a[j] for j in range(1, len(a))]
        residues = [-F(ev(p, -2), ev(a, -2))]
        residues += [-F(ev(p, x), (x+2)*ev(derivative, x)) for x in roots]
        assert all(x > 0 for x in residues) and sum(residues) == b[-1]
        terminal = polynomial_difference(polynomial_product([-1, 0, 1], D), [0] + N)
        completed_poly = polynomial_product(P, [-1, 1]) if h else P
        assert terminal == completed_poly
        moments = []  # a(y)/p(y) = sum moments[k] y^(-k-1).
        for k in range(8):
            moments.append(F(a[2-k] if k <= 2 else 0) +
                           sum(c*moments[k-j] for j, c in ((1, 1), (2, 4), (3, -2)) if k >= j))
        chebyshev = [[2], [0, 1]]  # L_j(z+z^-1)=z^j+z^-j.
        for _ in range(4):
            chebyshev.append(polynomial_difference([0] + chebyshev[-1], chebyshev[-2]))
        g = [sum(c*moments[j] for j, c in enumerate(poly)) for poly in chebyshev]
        J = [[g[abs(i-j)] for j in range(6)] for i in range(6)]
        assert g[0] == 2 and determinant(J) != 0
        assert matmul(matmul(transpose(C), J), C) == J
        v = solve_rational([[F(i == j)-C[i][j] for j in range(6)] for i in range(6)], [1, 0, 0, 0, 0, 0])
        dot = lambda x, y: sum(x[i]*J[i][j]*y[j] for i in range(6) for j in range(6))
        orbit, f = v, []
        for _ in range(15):
            f.append(dot(v, orbit))
            orbit = [row[0] for row in matmul(C, [[x] for x in orbit])]
        assert f[0] == F(2*ev(a, 2), ev(p, 2)) == -h and f[0]-f[1] == 1
        w = v if h else [x+y[0] for x, y in zip(v, matmul(C, [[x] for x in v]))]
        jw = [sum(J[i][j]*w[j] for j in range(6)) for i in range(6)]
        assert dot(w, w) < 0 and psd([[J[i][j]-jw[i]*jw[j]/dot(w,w) for j in range(6)] for i in range(6)])
        n = len(completed_poly)-1
        gram = [[f[abs(i-j)]+h for j in range(n)] for i in range(n)]
        shift = companion(completed_poly)
        assert all(x.denominator == 1 for row in gram for x in row)
        assert gram[0][0] == 0 and gram[0][1] == -1 and determinant(gram) != 0
        assert matmul(matmul(transpose(shift), gram), shift) == gram
        positive = [[gram[i][j]+gram[i][0]*gram[1][j]+gram[i][1]*gram[0][j] for j in range(2,n)] for i in range(2,n)]
        assert psd(positive) and determinant(positive) > 0
        print('interlacer', a, 'v=', v, 'root Gram determinant=', determinant(J), 'completed determinant=', determinant(gram))
    print('both causal-interlacer branches pass exactly')


def run_checks():
    start = perf_counter()
    cases = {
        "quadratic": ((F(1,2), F(3,4), F(3,4)), F(1,2), F(3,4)),
        "mass_above_one": ((F(1,4), F(3,4), F(3,4), F(1,4), F(3,4), F(3,4)), F(5,4), F(1,2)),
        "higher_toeplitz_reject": ((F(1,2), F(3,4), F(3,4), F(3,4)), F(1,2), F(3,4)),
        "n2": ((F(1,2), F(3,4)), F(1,2), F(3,4)),
        "zero_h": ((0, 0, 0), 0, 0),
        "mass_residue_reject": ((F(1,2), F(1,2)), 0, 0),
        "displacement_residue_reject": ((0, 0), 1, F(1,2)),
        "zero_delta": ((F(1,2),)*3, F(1,2), 0),
        "zero_delta_residue_reject": ((F(1,2), F(1,2), 0, F(1,2)), F(1,2), 0),
        "mass_reject": ((F(1,2), F(5,8), F(5,8)), F(1,2), F(7,8)),
        "sharp_period_bound": ((F(3,4), 0), F(3,4), F(3,4)),
        "salem_degree_ten": ((F(3,5), F(2,5)), F(28,5), F(1,5)),
    }
    results = {}
    for name, (r, h, delta) in cases.items():
        fixed = fixed_period_candidates(r, h, delta)
        direct = direct_period_candidates(r, h, delta)
        assert fixed == direct, (name, fixed, direct)
        solutions, stats = enumerate_completions(r, h, delta,
                                                max_nodes=100000, max_depth=1000)
        if delta < F(1, 2):
            assert bounded_period_completions(r, h, delta) == solutions
        results[name] = solutions
        print(name, "fixed=", len(fixed), "all_completions=", len(solutions),
              "periods=", sorted(map(len, solutions)), "stats=", stats)
    assert results["quadratic"] == {(F(1,2), F(-1,4), F(-1,4))}
    assert not results["higher_toeplitz_reject"]
    assert not results["mass_residue_reject"]
    assert not results["displacement_residue_reject"]
    assert psd(toeplitz((F(1,2), F(-1,4), F(-1,4))))
    assert not psd(toeplitz((F(1,2), F(-1,4), F(-1,4), F(-1,4))))
    target = (F(5,4), F(3,4), F(-1,4), F(-3,4), F(-1,4), F(3,4))
    assert target in results["mass_above_one"]
    assert sorted(map(len, results["mass_above_one"])) == [3, 6, 6, 12]
    assert sorted(map(len, results["sharp_period_bound"])) == [2, 4, 6, 8]
    assert results["salem_degree_ten"] == {(F(28,5), F(27,5))}
    # Explicit positive nonzero-frequency spectrum with insufficient mass.
    b = (F(7,4), F(-7,8), F(-7,8))
    assert psd(circulant(b)) and sum(b) == 0
    assert -sum(F(j*(3-j),6)*b[j] for j in range(3)) == F(7,12) > F(1,2)
    assert not fixed_period_candidates(*cases["mass_reject"])
    gram, shift = geometry_control()
    print("geometry unit-cusp Gram:", gram)
    print("geometry integral isometry:", shift)
    print("Salem completed polynomial (ascending):", salem_control())
    check_causal_interlacers()
    check_odd_period_bound()
    print("all exact checks passed; seconds=", round(perf_counter()-start, 6))


if __name__ == "__main__":
    run_checks()
