"""Exact checks for the rank-four interlacing supplement (RANK-FOUR.md).

Standard library only.  Run from any directory:

    python3 verify_rank_four.py

The script checks, with integer or rational arithmetic:

1. every spanning subset of PG(3,2) (all simple binary rank-four matroids):
   positive A, B, E, D and BE - AD > 0, and the fixed-line identity for every
   line of every such matroid;
2. the fixed-line identity and the two-point hyperplane-complement flag
   formulas on seeded subsets of PG(3,3) and PG(3,5);
3. the affine identities that turn the seven two-point flag formulas into
   A, B, E, D;
4. the arithmetic margins used for ternary matroids and for planes of at
   most 11 points.

These are checks of the written proof in RANK-FOUR.md, not a substitute for it.
"""
import itertools
import random
from fractions import Fraction as Fr
from math import comb


# ---------------------------------------------------------------- geometry

def projective_space(q):
    """Points, lines and planes of PG(3,q), q prime, as bitmasks."""
    pts = [v for v in itertools.product(range(q), repeat=4)
           if any(v) and next(x for x in v if x) == 1]
    index = {p: i for i, p in enumerate(pts)}

    def normalize(v):
        lead = next(x for x in v if x)
        inv = pow(lead, q - 2, q)
        return tuple(x * inv % q for x in v)

    lines, seen = [], set()
    for i, a in enumerate(pts):
        for j in range(i + 1, len(pts)):
            if (i, j) in seen:
                continue
            b = pts[j]
            mask = 0
            for s, t in itertools.product(range(q), repeat=2):
                v = tuple((s * x + t * y) % q for x, y in zip(a, b))
                if any(v):
                    mask |= 1 << index[normalize(v)]
            members = [k for k in range(len(pts)) if mask >> k & 1]
            seen.update((x, y) for x in members for y in members if x < y)
            lines.append(mask)
    planes = []
    for nv in pts:
        mask = 0
        for k, p in enumerate(pts):
            if sum(x * y for x, y in zip(nv, p)) % q == 0:
                mask |= 1 << k
        planes.append(mask)
    plane_lines = [[i for i, m in enumerate(lines) if m & P == m] for P in planes]
    return pts, lines, planes, plane_lines


def flats(geom, S):
    """Lines and planes of the restriction to S, or None if its rank is not 4."""
    pts, lines, planes, plane_lines = geom
    L = {}
    for i, m in enumerate(lines):
        c = m & S
        if c.bit_count() >= 2:
            L[i] = c
    P = []
    for mask, inside in zip(planes, plane_lines):
        c = mask & S
        if c.bit_count() < 3:
            continue
        own = [i for i in inside if i in L]
        if any(L[i] == c for i in own):  # collinear trace: not a plane
            continue
        P.append((c, own))
    if any(c == S for c, _ in P) or any(m == S for m in L.values()):
        return None
    if S.bit_count() < 4:
        return None
    return L, P


def coefficients(L, P, N):
    """A = beta(123), B = beta(13)+beta(23), E = beta(12), D = beta(2)."""
    f2, f3 = len(L), len(P)
    f12 = sum(m.bit_count() for m in L.values())
    f13 = sum(c.bit_count() for c, _ in P)
    f23 = sum(len(own) for _, own in P)
    f123 = sum(L[i].bit_count() for _, own in P for i in own)
    A = f123 - f12 - f13 - f23 + N + f2 + f3 - 1
    B = f13 + f23 - N - f2 - 2 * f3 + 2
    E = f12 - N - f2 + 1
    D = f2 - 1
    return (f2, f3, f12, f13, f23, f123), (A, B, E, D)


def fixed_line_value(L, P, E, D, K):
    """E times the bracket of the fixed-line identity for the line K."""
    k = L[K].bit_count()
    pencil = [own for _, own in P if K in own]
    r = len(pencil)
    coplanar = set(i for own in pencil for i in own)
    total = E * (r - 1) * (k - 1)
    for i, m in L.items():
        if i not in coplanar:  # skew to K
            total += D * (m.bit_count() - 1) - E
    for c, own in P:
        if K in own:
            continue
        s = c.bit_count()
        W = sum(L[i].bit_count() - 2 for i in own)
        e = sum(L[i].bit_count() - 1 for i in own) - s + 1
        total += E * (2 * s - 3 - W) - (D - E) * e
    return total


def two_point_formulas(L, P, plane, outside):
    """Seven flag numbers predicted by the two-point complement theorem."""
    x, y = outside
    H_lines = [i for i in L if L[i] & plane == L[i]]
    n = plane.bit_count()
    l = len(H_lines)
    u = sum(L[i].bit_count() for i in H_lines)
    secant = next(m for m in L.values() if m >> x & 1 and m >> y & 1)
    r = (secant & plane).bit_count()
    shared = []
    for i in H_lines:
        span_x = next(c for c, own in P if i in own and c >> x & 1)
        if span_x >> y & 1:
            shared.append(i)
    t = len(shared)
    k = sum(L[i].bit_count() for i in shared)
    j = 0 if r == 1 else n - k
    if r == 0:
        cover = 0
        for i in shared:
            assert cover & L[i] == 0, "shared lines meet"
            cover |= L[i]
    return (l + 2 * n + 1 - 2 * r,
            1 + 2 * l - t + j,
            u + 4 * n + 2 - 3 * r,
            n + 2 * u + 2 * l - k + 3 * j,
            3 * l + 2 * u - 2 * r * t + 3 * j,
            7 * u + (2 - 3 * r) * t - k + 6 * j), (n, l, u, r, t, k, j)


def two_point_coefficients(n, l, u, r, t, k, j):
    e = u - n - l + 1
    return (2 * e - 1 + r + (1 - r) * t + j,
            4 * u - 2 * n - 3 + 2 * r - k + (2 - 2 * r) * t + 4 * j,
            e + 2 * n - r - 1,
            l + 2 * n - 2 * r)


def check_matroid(geom, S, stats, all_lines, rng):
    fl = flats(geom, S)
    if fl is None:
        return
    L, P = fl
    N = S.bit_count()
    f, (A, B, E, D) = coefficients(L, P, N)
    assert min(A, B, E, D) > 0, (S, A, B, E, D)
    det = B * E - A * D
    assert det > 0, (S, A, B, E, D)
    stats["matroids"] += 1
    stats["min_det"] = min(stats["min_det"], det)
    for K in (L if all_lines else [rng.choice(sorted(L))]):
        assert fixed_line_value(L, P, E, D, K) == det, (S, K)
        stats["identities"] += 1
    full = S
    for c, own in P:
        rest = full & ~c
        if rest.bit_count() == 2:
            x = (rest & -rest).bit_length() - 1
            y = (rest & ~(1 << x)).bit_length() - 1
            pred, data = two_point_formulas(L, P, c, (x, y))
            actual = (f[0], f[1], f[2], f[3], f[4], f[5])
            assert pred == actual, (S, pred, actual)
            assert two_point_coefficients(*data) == (A, B, E, D), (S, data)
            stats["two_point"] += 1


def new_stats():
    return {"matroids": 0, "min_det": float("inf"), "identities": 0, "two_point": 0}


def binary_exhaustive():
    geom = projective_space(2)
    stats = new_stats()
    for S in range(1, 1 << 15):
        check_matroid(geom, S, stats, True, None)
    assert stats["matroids"] == 31232 and stats["min_det"] == 19, stats
    print("PG(3,2): all", stats["matroids"], "simple binary rank-four matroids have",
          "BE-AD>0 (minimum 19);", stats["identities"], "fixed-line identities;",
          stats["two_point"], "two-point complements match the flag formulas")


def seeded(q, samples, seed):
    geom = projective_space(q)
    pts, lines, planes, _ = geom
    n = len(pts)
    rng = random.Random(seed)
    stats = new_stats()
    for it in range(samples):
        if it % 2 == 0:  # random subset
            S = 0
            for i in rng.sample(range(n), rng.randint(5, min(n, 40))):
                S |= 1 << i
        else:  # part of a plane plus two outside points
            plane = rng.choice(planes)
            inside = [i for i in range(n) if plane >> i & 1]
            outside = [i for i in range(n) if not plane >> i & 1]
            S = 0
            for i in rng.sample(inside, rng.randint(3, len(inside))):
                S |= 1 << i
            for i in rng.sample(outside, 2):
                S |= 1 << i
        check_matroid(geom, S, stats, False, rng)
    print(f"PG(3,{q}): {stats['matroids']} seeded matroids with BE-AD>0;",
          stats["identities"], "fixed-line identities;",
          stats["two_point"], "two-point complements match the flag formulas")
    assert stats["two_point"] > 0


# ---------------------------------------------------------------- algebra

def two_point_algebra():
    """The two-point coefficient formulas follow from the seven flag formulas.

    Both sides are affine in (n, l, u, t, k, j) for fixed r, so agreement at
    the origin and the six unit vectors proves the identity.
    """
    names = ("n", "l", "u", "t", "k", "j")
    for r in (0, 1):
        for point in [dict.fromkeys(names, 0)] + [
                {m: int(m == v) for m in names} for v in names]:
            n, l, u, t, k, j = (point[m] for m in names)
            f2 = l + 2 * n + 1 - 2 * r
            f3 = 1 + 2 * l - t + j
            f12 = u + 4 * n + 2 - 3 * r
            f13 = n + 2 * u + 2 * l - k + 3 * j
            f23 = 3 * l + 2 * u - 2 * r * t + 3 * j
            f123 = 7 * u + (2 - 3 * r) * t - k + 6 * j
            N = n + 2
            A = f123 - f12 - f13 - f23 + N + f2 + f3 - 1
            B = f13 + f23 - N - f2 - 2 * f3 + 2
            E = f12 - N - f2 + 1
            D = f2 - 1
            assert (A, B, E, D) == two_point_coefficients(n, l, u, r, t, k, j)
    print("two-point complement: A, B, E, D follow from the seven flag formulas")


def margins():
    C = comb
    # Ternary planes with h >= 1, 3 <= w <= floor(s(s-1)/6), cleared by 2w-1.
    low = [(2 * s - 6) * 5 - (C(s - 1, 2) - 3) for s in range(5, 12)]
    high = [(2 * s - 3 - w) * (2 * w - 1) - (C(s - 1, 2) - w)
            for s in range(5, 12) for w in [s * (s - 1) // 6]]
    assert low == [17, 23, 28, 32, 35, 37, 38], low
    assert high == [17, 31, 44, 56, 53, 37, 8], high
    # Planes of at most 11 points with h >= 1 and w >= 11, cleared by 2w-5.
    m11 = [((2 * s - 14) * 17 - (C(s - 1, 2) - 11),
            (2 * s - 3 - w) * (2 * w - 5) - (C(s - 1, 2) - w))
           for s in (9, 10, 11) for w in [s * (s - 1) // 6]]
    assert m11 == [(51, 41), (77, 29), (102, 4)], m11
    # Convexity endpoints: s(s-1)/6 <= 2s-3 exactly for 2 <= s <= 11.
    assert all((s * (s - 1) <= 6 * (2 * s - 3)) == (2 <= s <= 11) for s in range(2, 40))
    assert all((k - 2) * 6 <= k * (k - 1) for k in range(2, 200))
    # w <= 10 forces w <= s+1 for planes of size 3..11.
    assert all(min(10, s * (s - 1) // 6) <= s + 1 for s in range(3, 12))
    # Full ternary plane: E = 12m+27, E - D - E/9 >= ((m-4)^2+20)/3, and the
    # local inequality is an equality at h = 8/9.
    for m in range(0, 60):
        p = C(m, 2)
        E = C(12 + m, 2) - 39 - p
        assert E == 12 * m + 27
        lower = Fr(15 - m) + Fr(2 * p, 3)  # lower bound for E - D = W - N + 2
        assert lower - Fr(E, 9) == Fr((m - 4) ** 2 + 20, 3)
    h = Fr(8, 9)
    assert 13 * (3 * h - 1) == (1 + h) * 12 - 1
    # Twelve-point ternary plane: E <= 12m+24 and the bound 101/16 > 0.
    for m in range(0, 60):
        p = C(m, 2)
        Emax = C(11 + m, 2) - 31 - (p - m)
        assert Emax == 12 * m + 24
        lower = 12 - m + Fr(2 * (p - m), 3)
        assert lower - Fr(Emax, 24) == 11 - Fr(5 * m, 2) + Fr(m * m, 3)
        assert 11 - Fr(5 * m, 2) + Fr(m * m, 3) >= Fr(101, 16)
    h = Fr(23, 24)
    assert 9 * (3 * h - 1) + 4 * (2 * h - 1) == (1 + h) * 11 - 1
    # The two tau bounds: c(c+1)-3W-2(c-W)(2W-1) and c(c+1)-9W-2(c-W)(2W-5).
    for c in range(0, 80):
        for W in range(0, c + 1):
            x = c - 2 * W
            assert c * (c + 1) - 3 * W - 2 * (c - W) * (2 * W - 1) == x * x + 3 * x + W
            assert c * (c + 1) - 9 * W - 2 * (c - W) * (2 * W - 5) == x * x + 11 * x + 3 * W
    print("ternary and 11-point-plane margins: all positive and as stated")


if __name__ == "__main__":
    two_point_algebra()
    margins()
    binary_exhaustive()
    seeded(3, 1500, 675)
    seeded(5, 400, 675)
    print("all checks passed")
