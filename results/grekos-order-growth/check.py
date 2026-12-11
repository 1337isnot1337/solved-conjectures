"""Local arithmetic checks. These tests are not used in the proof."""

from itertools import combinations_with_replacement, product
from math import isqrt


def prime_after(n):
    n += 1
    while any(n % i == 0 for i in range(2, isqrt(n) + 1)):
        n += 1
    return n


def coefficients(n, pos, neg):
    if n == 0:
        yield ()
        return
    for a in range(-neg, pos + 1):
        for tail in coefficients(n - 1, pos - max(a, 0), neg + min(a, 0)):
            yield (a,) + tail


def signed_vectors():
    count = 0
    for h in range(3, 8):
        v = h - 1
        p = prime_after(8 * h)
        for c in coefficients(v, v - 1, v - 1):
            if not any(c):
                continue
            j = next(i for i in range(1, v) if c[i] != c[0])
            u = [0] * v
            u[0] = c[j] * pow(c[j] - c[0], -1, p) % p
            u[j] = (1 - u[0]) % p
            assert sum(u) % p == 1
            assert sum(x * y for x, y in zip(u, c)) % p == 0
            count += 1
    print(f"{count} nonzero coefficient vectors")


def pairs(B, q):
    witnesses = {(a + b) % q: (a, b) for a in B for b in B}
    assert len(witnesses) == q
    return witnesses


def block_lifts():
    # Small example at h=3. The gap is centered at M/2 here.
    C = [0, 1, 2, 4, 5, 9]
    m, M = 12, 192
    B = [16 * c + i for c in C for i in range(9)]
    old, new = pairs(C, m), pairs(B, M)
    assert not ({(x - y) % M for x in B for y in B} & set(range(90, 103)))
    R, X, h, L = 30, 156, 3, 13
    assert X % m == 0 and X > h * (R + m)
    H = [X * M ** j for j in range(L + 1)]
    cases = 0
    for boundary in [X] + [2 * h * d for d in H[1:]]:
        for n in range(max(X, boundary - 193), boundary + 194):
            i = max([0] + [j for j in range(1, L + 1) if 2 * h * H[j] <= n])
            u = list(old[n % m])
            D = m
            if i:
                u[0] += (n - sum(u)) % X
                D = X
                for _ in range(i):
                    assert (n - sum(u)) % D == 0
                    a, b = new[((n - sum(u)) // D) % M]
                    u[0] += a * D
                    u[1] += b * D
                    D *= M
            u.append(0)
            u = [R + 1 + (z - R - 1) % D for z in u]
            assert sum(u) <= n and (n - sum(u)) % D == 0
            u[0] += n - sum(u)
            assert sum(u) == n
            for z in u:
                assert z > R and z % m in C
                assert sum(z // d % M not in B for d in H[:-1]) <= 2
            cases += 1
    print(f"{cases} lifts near digit transitions")


def row_residues():
    # Test the row alternatives and the centered lift, including
    # the shortest possible row (two positions and one mark).
    m, b, R, H = 12, 6, 7, 1008
    P = [0, 1, 2, 4, 5, 9]
    W = pairs(P, m)
    assert b not in P and H > 4 * 3 * (R + 6 * m)
    cases = 0
    for n in range(H, 2 * H):
        y = n % m
        if y == 0:
            row, mark = W[-b % m], b
        else:
            row, mark = W[y] + (0,), 0
        for k in (3, 4):
            for slots, c in ((row, mark), (W[y] + (0,) * (k - 2), 0)):
                spare = k - 1 - len(slots)
                if spare >= 0:
                    assert all((sum(slots) + sum(extra)) % m
                               for extra in product(P, repeat=spare))
                S = H // 2 + (n - H // 2) % H
                q = (n - S) // H
                avg = (S - c) // len(slots)
                u = [avg - (avg - x) % m for x in slots[:-1]]
                u.append(S - c - sum(u))
                assert q >= 0 and sum(u) + q * H + c == n
                assert all(R < z < H for z in u)
                assert tuple(z % m for z in u) == slots
                cases += 1
    print(f"{cases} marked and unmarked row lifts")


def force_row():
    rows = [(0, 1), (2, 3, 4), (5, 6, 7, 8)]
    choices = list(product(*rows))
    cases = 0
    for r in range(2, 8):
        F = r + 2
        for labels in combinations_with_replacement(range(-1, 9), r):
            # Label -1 stands for a term with quotient zero.
            forced = any(set(row) <= set(labels) for row in rows)
            missed = [d for d, selection in enumerate(choices)
                      if set(selection).isdisjoint(labels)]
            assert forced == (not missed)
            for d in missed:
                max_lower = r * (F ** d - 1) + r - 1
                assert max_lower // F ** d < F - 1
            cases += 1
    print(f"{cases} multisets of position labels")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    signed_vectors()
    block_lifts()
    row_residues()
    force_row()
