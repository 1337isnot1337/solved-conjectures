"""Checks for the examples in PROOF.md. Standard library only.

The proof of Theorem 1 uses no computation. For the example of codimension four and
type two this file picks explicit integer functionals and checks, modulo a prime, the
two rank conditions used in Section 3.2. A full rank modulo p is a full rank over the
rationals, so the same integers give an example in characteristic zero.
"""
from hashlib import sha256
from math import comb

p = 2**31 - 1


def P(n):
    return comb(n + 2, 2) if n >= 0 else 0


def need(ok, what):
    if not ok:
        raise SystemExit("FAILED: " + what)
    print("ok:", what)


def rank(rows):
    rows = [[a % p for a in r] for r in rows]
    n, k = len(rows[0]), 0
    for col in range(n):
        piv = next((i for i in range(k, len(rows)) if rows[i][col]), None)
        if piv is None:
            continue
        rows[k], rows[piv] = rows[piv], rows[k]
        inv = pow(rows[k][col], -1, p)
        top = [a * inv % p for a in rows[k][col:]]
        for i in range(k + 1, len(rows)):
            c = rows[i][col]
            if c:
                rows[i][col:] = [(a - c * b) % p for a, b in zip(rows[i][col:], top)]
        k += 1
        if k == len(rows):
            break
    return k


def stream(label):
    """Fixed integers from SHA-256. A linear recurrence would give matrices of low rank."""
    n = 0
    while True:
        yield int.from_bytes(sha256(f"{label}:{n}".encode()).digest()[:4], "big") % p
        n += 1


def curve(c, l):
    """R_l for q = y^(c-1) w - z^c. The monomial y^a z^b w^d is s^(ca+(c-1)b) t^(b+cd)."""
    return sorted({b + c * d for d in range(l + 1) for b in range(min(c, l + 1 - d))})


def ternary(l):
    return [(a, b, l - a - b) for a in range(l + 1) for b in range(l + 1 - a)]


# The counts in Sections 2 and 3.
need(all(P(n) - P(n - d) == d * (n + 1) - comb(d, 2) for n in range(80) for d in range(n + 2)), "identity (1)")
need(all((t - 1) * (m + 1) < 3 * m + 5 for t in range(1, 5) for m in range(1, 10**4)), "types one to four are excluded")


def H(c, l):
    return P(l) - P(l - c)


need(all(len(curve(c, l)) == H(c, l) for c in (2, 5, 19, 21) for l in range(70)), "Hilbert function of the curve")
def dips(c, e, first, bound):
    v = [H(c, l) + P(e - l) for l in range(first, first + 4)]
    return v == [v[0], v[0] - 1, v[0] - 1, v[0]] and H(c, first + 3) <= bound


need(all(dips(c, 2 * c + 1, c + 1, P(c - 3) + P(c - 4)) for c in range(19, 200)), "codimension four entries, 19 <= c < 200")
need(all(dips(c, 3 * c, 2 * c, 4 * P(c - 3)) for c in range(21, 200)), "codimension three entries, 21 <= c < 200")

# The explicit example of codimension four, type two and socle degree 39.
c, e = 19, 39
r = stream("level")
F1 = dict(zip(curve(c, e), r))
F = dict(zip(curve(c, e), r))
G = dict(zip(ternary(e), r))
rows = [[F1[f + g] for g in curve(c, 16)] + [F[f + g + c] for g in curve(c, 15)] for f in curve(c, 23)]
need(len(rows) == 285 and len(rows[0]) == 289 and rank(rows) == 285, "F1 and wF generate all functionals in degree 23")
mon = ternary(19)
rows = [[G[(a + i + 1, b + j, d + k)] for (i, j, k) in mon] for (a, b, d) in mon]
need(len(rows) == 210 and rank(rows) == 210, "no nonzero ternary form of degree 19 kills xG")
rows = [[F1[f + g] for f in curve(c, 24)] for g in curve(c, 15)] + [[F[f + g + c] for f in curve(c, 24)] for g in curve(c, 14)]
need(len(rows) == 256 and rank(rows) == 256, "no relation between F1 and wF in degree 24")
h = [(l + 1) ** 2 if l <= 19 else H(c, l) + P(e - l) if l <= 23 else 2 * P(e - l) + P(e - l - 1) for l in range(e + 1)]
need(h[18:25] == [361, 400, 438, 437, 437, 438, 392] and h[-3:] == [15, 7, 2], "Hilbert function " + str(h))

# The Gorenstein example of codimension five and socle degree 16.
A, B = dict(zip(ternary(15), r)), dict(zip(ternary(15), r))
rows = [[Q[(a + i, b + j, d + k)] for Q in (A, B) for (i, j, k) in ternary(6)] for (a, b, d) in ternary(9)]
need(rank(rows) == 55 and [P(7) + P(9), 2 * P(8), P(9) + P(7)] == [91, 90, 91], "codimension five, type one")
