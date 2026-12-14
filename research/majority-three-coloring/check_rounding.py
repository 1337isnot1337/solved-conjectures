"""Integer certificate for ROUNDING.md. Uses only the standard library."""

from fractions import Fraction
from itertools import accumulate
from math import comb
from pathlib import Path


K = 26           # Number of triples with nonzero weights
B = 160          # First triple beyond the finite calculation
D = 260          # First degree beyond the finite calculation
SCALE = 200_000_000


def read_weights():
    path = Path(__file__).with_name("rounding-weights.txt")
    data = list(map(int, path.read_text(encoding="ascii").split()))
    assert len(data) == 9 * comb(K, 2) and min(data) >= 0
    entries = iter(data)
    weights = [[0] * (3*K) for _ in range(3*K)]
    for u in range(3*K):
        for v in range(3 * (u//3 + 1), 3*K):
            weights[u][v] = weights[v][u] = next(entries)
    assert next(entries, None) is None
    return weights


def prefixes(row, own):
    columns = [[row[3*i + r] for i in range(K) if i != own] for r in range(3)]
    assert all(x >= y >= z for x, y, z in zip(*columns))
    assert all(col == sorted(col, reverse=True) for col in columns)
    # Twice the prefix sums, with all target triples from K on having weight zero.
    result = [list(accumulate((2*w for w in col), initial=0)) for col in columns]
    assert sum(p[-1] for p in result) == 2 * sum(row)
    return [p + [p[-1]] * D for p in result]


def cases():
    # Coefficients of (2+x)^a (1+2x)^b, starting at a=0.
    for b in range((D + 1)//2):
        coeff = [comb(b, j) * 2**j for j in range(b + 1)]
        for a in range(D - 2*b):
            den = 3**(a+b)
            tails = list(accumulate(reversed(coeff), initial=0))
            assert tails[-1] == den
            for c in range(3):
                for f in range((D - 1 - a - 2*b - c)//3 + 1):
                    d = a + 2*b + 3*f + c
                    reach = min(B - 1, (2*d - c)//3, 2*b + 4*f + c)
                    threshold = (d + 1)//2 if d < 59 else d//2
                    count = max(0, a + b + f - threshold)
                    prob = (SCALE * tails[count] + den - 1)//den
                    yield c, d, reach, prob, a+b+f, b+f, f
            coeff = [2*x + y for x, y in zip(coeff + [0], [0] + coeff)]


def verify():
    weights = read_weights()
    prefix = [prefixes(row, u//3) for u, row in enumerate(weights)]
    plain = [[0]*B for _ in range(3)]
    large = [[0]*K for _ in range(3)]
    small = [[] for _ in range(3)]
    tested = 0
    for c, d, reach, prob, n1, n2, n3 in cases():
        tested += 1
        plain[c][reach] = max(plain[c][reach], prob)
        if d >= 90:
            j = min(K - 1, reach)
            large[c][j] = max(large[c][j], prob)
        else:
            small[c].append((reach, prob, n1, n2, n3))
    assert tested == 1_490_125

    # A case applies to each index i <= reach.
    for row in plain + large:
        for i in reversed(range(len(row) - 1)):
            row[i] = max(row[i], row[i+1])

    def bound(i, rank, c):
        if i >= K:
            return plain[c][i]
        u = 3*i + rank
        x, y, z = prefix[u]
        cost = sum(weights[u])
        # The row sum bounds the entire adjustment at every large degree.
        best = large[c][i] + cost
        for reach, prob, n1, n2, n3 in small[c]:
            if reach >= i:
                best = max(best, prob + x[n1] + y[n2] + z[n3] - cost)
        return best

    total = 0
    for i in range(B):
        transitive = sum(bound(i, r, r) for r in range(3))
        cyclic = sum(bound(i, r, 1) for r in range(3))
        total += max(transitive, cyclic)

    assert total == 199_913_550
    assert Fraction(8, 9)**3 < Fraction(11, 12)**4
    tail = 3*B * Fraction(8, 9)**(D//2) + 36 * Fraction(11, 12)**B
    assert tail < Fraction(1399, 10**7)
    assert Fraction(total, SCALE) + tail < Fraction(9998, 10000)
    print(tested, "cases. Finite part", total, "/", SCALE)
    print("Tail below 1399/10000000. Sum below 0.9998.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    verify()
