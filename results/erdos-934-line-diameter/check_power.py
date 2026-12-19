"""Exact parameter exclusion for distance-regular graphs in the line diameter problem."""

from collections import Counter
from fractions import Fraction as F
from itertools import pairwise
from math import ceil, floor, isqrt

counts = Counter()
PRIMES = {p for p in range(2, 212) if all(p % q for q in range(2, isqrt(p) + 1))}


def test(d, c, b, rev):
    """rev is a_(k-1),...,a_1. Use the actual shell sizes once complete."""
    counts["full"] += 1
    if d % (1 + rev[-1]):
        return
    bs = [d] + [d - 1 - a for a in reversed(rev)] + [b]
    n = f = 1
    for t in bs[:-1]:
        f *= t
        n += f
    if f * b % c:
        return
    n += f * b // c
    if n * d % 2 or n < 2 * (d - 1) * d ** (len(bs) - 2):
        return
    counts["candidate"] += 1
    # Entries at step j count walks to the root, one value per level.
    cs = [0] + [1] * (len(bs) - 1) + [c]
    bs.append(0)
    steps = [(u, d - u - v, v) for u, v in zip(cs, bs, strict=True)]
    row = [1] + [0] * (len(bs) - 1)
    for j in range(1, max(PRIMES) + 1):
        padded = [0] + row + [0]
        row = [
            u * padded[i] + a * padded[i + 1] + v * padded[i + 2]
            for i, (u, a, v) in enumerate(steps)
        ]
        if j in PRIMES and n * row[0] % j:
            counts["last prime"] = max(j, counts["last prime"])
            return
    raise ValueError(("array survived", d, c, b, n, rev))


def extend(d, c, b, A, N, D, rev, z=0, M=0, v=0, w=0):
    # N/D starts at ((b+c)/c)/(2-2/d-1/(d-1)). Each extension
    # contributes a factor (d-1-a)/d. Keep only ratios above one.
    # For z>0 also reconstruct the W ratios backwards from v/w.
    lo = 0
    if z:
        # predecessor ratio ((z+a)*v-(d-1-a)*w)/v lies in (0,M].
        t = (d - 1) * w - z * v
        lo = max(0, t // (v + w) + 1)
        A = min(A, (t + M * v) // (v + w))
    D *= d
    for a in range(lo, A + 1):
        new = N * (d - 1 - a)
        if new <= D:
            break
        p = (z + a) * v - (d - 1 - a) * w
        rev.append(a)
        if len(rev) >= 2 and (not z or p * z == d * v):
            test(d, c, b, rev)
        extend(d, c, b, a, new, D, rev, z, M, p, v)
        rev.pop()


def small():
    """Enumerate valencies through 279, including possible irrational eigenvalues."""
    for d in range(4, 280):
        for c in range((d + 1) // 2, d):
            r = d - c
            for b in range(c + 1, d):
                T = b - r
                Z = max(T, r * r // c)
                limit = min(d - 1 - b, d * (b - c) // (b + c))
                N, D = d * (b + c) * (d - 1), c * (2 * (d - 1) ** 2 - d)
                start = 0
                if Z * Z >= 4 * d:
                    M = (Z - isqrt(Z * Z - 4 * d) + 1) // 2
                    # W_i <= M. One substitution in z = T + h gives
                    # z <= T + (r+U)(M+1)/(d+U) for U = T+M+1.
                    U = T + M + 1
                    if r * r * (d + U) > c * (T * (d + U) + (r + U) * (M + 1)):
                        continue
                    start = max(0, Z - 2 * M - isqrt(4 * d))
                    # If A<start we know z is integral.
                    if start:
                        for z in range(
                            max(T + 1, (r * r + c - 1) // c), min(T + M, d - 1) + 1
                        ):
                            v, w = (z - T) * (d + z) - (r + z), r + z
                            if 0 < v <= M * w:
                                extend(
                                    d, c, b, min(limit, start - 1), N, D, [], z, M, v, w
                                )
                for A in range(start, limit + 1):
                    if N * (d - 1 - A) * (d - 1) <= D * d * d:
                        break
                    extend(d, c, b, A, N * (d - 1 - A), D * d, [A])


def boxes(d, mesh=512):
    """All valencies at least d. Keep boxes for (z/valency,r/valency)."""
    e = F(1, d)
    s = F(1, isqrt(d))

    def visit(x, X, u, U, g):
        # a,A enclose a_(k-1)/valency, w,W enclose W_(k-1)
        # and b,B enclose a_(k-2)/valency.
        if u * u > X * (1 - u) or x > U + 9 * e:
            return
        a = max(0, (u - X) / 2)
        A = (U - x + g * e) / 2
        if A < 0 or a > (2 * U + X - 1) / (1 + X):
            return
        w = (g * (1 + x) + u + x) / (2 - u + X)
        W = (g * (1 + X) + U + X) / (2 - U + x)
        if w > 5:
            return
        b = max(0, (1 - e - X * W) / (1 + W))
        B = min(A, (1 - (x - 5 * e) * w) / (1 + w))
        if b > B or (1 - a) * (1 - b) * (1 + X) / (1 - U) + F(1, d - 1) <= 2 - 2 * e:
            return
        if x * x - 2 * e > max(B + 2 * s, A + s + 5 * e):
            return
        if X - x <= F(1, mesh):
            yield g, x, X, u, U
            return
        m, n = (x + X) / 2, (u + U) / 2
        for p, q in [(x, m), (m, X)]:
            for v, z in [(u, n), (n, U)]:
                yield from visit(p, q, v, z, g)

    for g in range(10):
        yield from visit(F(1, 8), F(5, 8), F(0), F(1, 2), g)


def large():
    # A box is valid for every valency at or above its lower cutoff.
    # Shared boundaries can visit the same tuple more than once.
    if list(boxes(6000)):
        raise ValueError("Unbounded interval not excluded")
    limits = [280, 500, 800, 1200, 1600, 2200, 3000, 4000, 5000, 6000]
    for low, high in pairwise(limits):
        rects = list(boxes(low))
        print("Valencies", low, "to", high - 1, "boxes", len(rects), flush=True)
        for g, x, X, u, U in rects:
            for d in range(low, high):
                for z in range(ceil(x * d), floor(X * d) + 1):
                    for r in range(ceil(u * d), floor(U * d) + 1):
                        if (g + r - z) % 2:
                            continue
                        A = (g + r - z) // 2
                        c = d - r
                        b = z + r - 2
                        if not (0 <= A <= d - 1 - b and b > c and z * c >= r * r):
                            continue
                        N, D = d * (b + c) * (d - 1), c * (2 * (d - 1) ** 2 - d)
                        if N * (d - 1 - A) * (d - 1) <= D * d * d:
                            continue
                        v, w = g * (d + z) + r + z, 2 * d - r + z
                        if 0 < v <= 5 * w:
                            extend(d, c, b, A, N * (d - 1 - A), D * d, [A], z, 5, v, w)


if __name__ == "__main__":
    for phase in (small, large):
        counts.clear()
        phase()
        print(phase.__name__, dict(counts), flush=True)
    print("All arrays excluded.")
