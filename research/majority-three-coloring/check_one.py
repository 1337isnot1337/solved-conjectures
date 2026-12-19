"""Integer certificate for ONE.md. Python 3.8+, standard library only."""

from fractions import Fraction
from itertools import product
from math import comb
from pathlib import Path

M, D, B, H = 10**9, 260, 160, 43
if not __debug__:
    raise SystemExit("Run with assertions enabled")


def read_weights(name, K, expected_entries):
    data = Path(__file__).with_name(name + "-weights.txt").read_text().split()
    it = iter(map(int, data))
    W = [[0] * (3 * K) for _ in range(3 * K)]
    for u in range(3 * K):
        for v in range(3 * (u // 3 + 1), 3 * K):
            W[u][v] = W[v][u] = next(it)
    assert next(it, None) is None and len(data) == 9 * K * (K - 1) // 2

    # +w at v-k if its degree is below h.
    # -w at v if its degree is below h and its earlier walk has a tie.
    bonus = [[0] * (H + 1) for _ in range(3 * K)]
    deduction = [[0] * (H + 1) for _ in range(3 * K)]
    entries = 0
    for line in Path(__file__).with_name(name + "-ties.txt").read_text().splitlines():
        v, k, *pairs = map(int, line.split())
        assert 1 <= k <= 2 and k <= v < 3 * K and len(pairs) % 2 == 0
        for h, w in zip(pairs[::2], pairs[1::2]):
            assert 1 <= h <= H and w >= 0
            entries += 1
            for d in range(h):
                bonus[v - k][d] += w
                deduction[v][d] += w
    assert entries == expected_entries
    return W, bonus, deduction


def check_degree_21():
    # Replace a by a+2. Only X=11 (lost if both extra trials miss)
    # and X=10 (gained if both hit) contribute to the difference.
    largest = Fraction()
    for c in range(3):
        for f in range(8):
            for b in range(11):
                a = 21 - 2 * b - 3 * f - c
                if a < 0:
                    continue

                def at(j, a=a, b=b, f=f):
                    i = j - f
                    return sum(
                        comb(a, i - h) * 2 ** (a - i + h) * comb(b, h) * 2**h
                        for h in range(b + 1)
                        if 0 <= i - h <= a
                    )

                loss = Fraction(4 * at(11) - at(10), 9 * 3 ** (a + b))
                largest = max(largest, loss)
    print("Maximum loss for one degree 21", largest)
    assert largest == Fraction(240787456, 31381059609) < Fraction(77, 10000)


def tables(K, cost):
    # -1 denotes an impossible clipped degree. At H include zero even
    # without a finite case, to allow a degree at least D.
    A = [
        [[[[-1] * H + [0] for _ in range(K)] for _ in range(K)] for _ in range(K)]
        for _ in range(3)
    ]
    plain = [[0] * B for _ in range(3)]
    for b in range((D + 1) // 2):
        coeff = [comb(b, j) * 2**j for j in range(b + 1)]
        for a in range(D - 2 * b):
            tails = [0]
            for q in reversed(coeff):
                tails.append(tails[-1] + q)
            den = 3 ** (a + b)
            assert tails[-1] == den
            for c in range(3):
                row = A[c][min(a, K - 1)][min(b, K - 1)]
                for f in range((D - 1 - a - 2 * b - c) // 3 + 1):
                    d = a + 2 * b + 3 * f + c
                    w = cost(a, b, f, c, d, tails, den)
                    if w is None:
                        continue
                    assert w >= 0
                    t = min(f, K - 1)
                    s = min(d, H)
                    row[t][s] = max(row[t][s], w)
                    reach = min(B - 1, (2 * d - c) // 3, 2 * b + 4 * f + c)
                    plain[c][reach] = max(plain[c][reach], w)
            coeff = [2 * x + y for x, y in zip(coeff + [0], [0] + coeff)]
    for c in range(3):
        T = A[c]
        for a, b, f in product(range(K - 1, -1, -1), repeat=3):
            row = T[a][b][f]
            if a + 1 < K:
                row = list(map(max, row, T[a + 1][b][f]))
            if b + 1 < K:
                row = list(map(max, row, T[a][b + 1][f]))
            if f + 1 < K:
                row = list(map(max, row, T[a][b][f + 1]))
            T[a][b][f] = row
        for i in range(B - 2, -1, -1):
            plain[c][i] = max(plain[c][i], plain[c][i + 1])
    return A, plain


def side(row, i, surplus, earlier, strict=False):
    K = len(row) // 3
    direction = 1 if earlier else -1
    targets = range(i - 1, -1, -1) if earlier else range(i + 1, K)
    positions = (2, 1, 0) if earlier else (0, 1, 2)
    states = {(0, 0, 0): 0}
    for t, j in enumerate(targets):
        options = []
        for signs in product((-1, 1), repeat=3):
            price = sum(signs[r] * row[3 * j + r] for r in range(3))
            step, need = 0, -3
            for r in positions:
                step += direction * signs[r]
                need = max(need, int(strict) - step)
            k = signs.count(1)
            options.append((need, price, k == 1, k == 2, k == 3))
        new = {}
        for (a, b, f), price in states.items():
            start = surplus + direction * (2 * (a + 2 * b + 3 * f) - 3 * t)
            assert start >= 0
            for need, g, x, y, z in options:
                if start >= need:
                    key = (a + x, b + y, f + z)
                    if key not in new or new[key] < price + g:
                        new[key] = price + g
        assert new
        states = new
    return [(a, b, f, p) for (a, b, f), p in states.items()]


def bound(name, K, entries, cost, tail_factor):
    W, bonus, deduction = read_weights(name, K, entries)
    A, plain = tables(K, cost)

    def score(i, r, c):
        v = 3 * i + r
        right = side(W[v], i, 2 - 2 * c if r == 0 else 2 - r, False)
        values = []
        for strict in (False, True):
            if strict and r == 2 and c == 1:
                continue  # the preceding two positions already tie
            left = side(W[v], i, 2 * c - 2 if r == 2 else r, True, strict)
            shift = [x - (0 if strict else y) for x, y in zip(bonus[v], deduction[v])]
            assert shift[H] == 0
            T = {}
            for a in range(K):
                for b in range(K - a):
                    for f in range(K - a - b):
                        T[a, b, f] = max(
                            q + w for q, w in zip(A[c][a][b][f], shift) if q >= 0
                        )
            values.append(
                max(
                    p + q + T[a + x, b + y, f + z]
                    for a, b, f, p in left
                    for x, y, z, q in right
                )
            )
        return max(values)

    blocks = []
    for i in range(K):
        middle = score(i, 1, 1)
        blocks.append(
            middle
            + max(score(i, 0, 0) + score(i, 2, 2), score(i, 0, 1) + score(i, 2, 1))
        )
    priced = sum(blocks)
    later = sum(
        max(plain[0][i] + plain[1][i] + plain[2][i], 3 * plain[1][i])
        for i in range(K, B)
    )
    assert Fraction(8, 9) ** 3 < Fraction(11, 12) ** 4
    err = tail_factor * (
        3 * B * Fraction(8, 9) ** (D // 2) + 36 * Fraction(11, 12) ** B
    )
    return priced, later, err


def check(weighted=False, restricted=False):
    assert not (weighted and restricted)
    if restricted:
        name, K, entries = "zero", 31, 1166
    else:
        name, K, entries = "one", 30, 1636

    def cost(a, b, f, c, d, tails, den):
        if restricted and d % 2 and d < 23:
            return None
        length = max(0, a + b + f - d // 2)
        # Score 1 for a violation and another 1 if the
        # violation is not a unit excess at an odd d below 31.
        if not weighted:
            mass = tails[length]
        elif d % 2 == 0 or d >= 31:
            mass = 2 * tails[length]
        else:
            mass = tails[length] + tails[max(0, length - 1)]
        return (M * mass + den - 1) // den

    priced, later, err = bound(name, K, entries, cost, 1 + int(weighted))
    print("Score with the extra penalty" if weighted else "Ordinary count")
    if restricted:
        print("Restricted outdegrees")
    print("Weighted total", priced, "/", M)
    print("Unweighted total", later, "/", M)
    print("Tail below", 1 + int(10**7 * err), "/", 10**7)
    total = Fraction(priced + later, M) + err
    print("Overall below", 1 + int(10**7 * total), "/", 10**7)
    if restricted:
        assert (priced, later) == (973_191_809, 15_870_939)
        assert total < Fraction(9_892_027, 10**7)
        assert total + Fraction(77, 10_000) < 1
    elif weighted:
        assert (priced, later) == (1_960_284_557, 37_321_774)
        assert total < Fraction(19_978_861, 10**7)
    else:
        assert (priced, later) == (1_880_961_524, 18_661_013)
        assert total < Fraction(18_997_625, 10**7)


if __name__ == "__main__":
    check_degree_21()
    check()
    check(weighted=True)
    check(restricted=True)
