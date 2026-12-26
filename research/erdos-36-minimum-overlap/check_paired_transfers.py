"""Exact author checks for paired-transfers.md."""

import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_cyclic_propagation import leading
from check_end_depths import moved_peak
from check_monotone_runs import data, qualifies
from check_propagating_changes import endpoints, radius
from check_real_exchange_cutoff import corr, exchange, require, slope
from check_reflected_turns import locally_flat, marked, read
from check_two_long_exchanges import fine_peaks, quad

EXIT = "10101111100010111101001000001001"
RISE = "11000110000011111011111000000011"
REVERSED = "10110000111001"
UP = "10101101100000111001"
LATE = "1010010111111110000000101001"


def test(a, K, early=False, late=0):
    h = a.index(0)
    if not h or h != a[::-1].index(0):
        return False
    z = [x + y - 1 for x, y in zip(a, a[::-1], strict=True)]
    for k in K:
        x = read(a, k)
        j = abs(k)
        rise = radius(k, K) > 0 and x[j] < x[j - 1]
        if early:
            if j < h or z[j] > z[j + h] or (rise and z[j] == z[j + h]):
                return False
        elif rise:
            return False
        if locally_flat(a, k, h, K):
            if late:
                if late * (z[j] - z[j + h]) > 0 or (
                    x[-j] < x[-1 - j] and z[j] == z[j + h]
                ):
                    return False
                continue
            if z[j] > z[j + h] or z[j - 1] > z[j - 1 + h]:
                return False
            if x[-j] < x[-1 - j] and z[j - 1] == z[j - 1 + h]:
                return False
    return True


def path(a, limit, early=False, late=0):
    N = len(a)
    h = a.index(0)
    diff = [x - y for x, y in zip(a, a[::-1], strict=True)]
    d = next((i for i, x in enumerate(diff) if x), N // 2)
    coeffs = {4 if early else 6 * h - 2: Counter([N - h - 1])}
    if late:
        coeffs = {6 * h + 2: Counter({N - h - 1: late})} if h <= limit else {}
    for s in range(1, limit + 1):
        row = Counter([s, N - s])
        if s > d:
            row[N - d - 1] -= sum(diff[:s]) * diff[d]
        coeffs[6 * s + 1] = row
    moves = {}
    remaining = set(range(N))
    for power, row in sorted(coeffs.items()):
        x = [0] * N
        for s, count in row.items():
            for i, u in enumerate(exchange(a, s)):
                x[i] += u * count
        require(not sum(x), "column balance")
        for i in list(remaining):
            if x[i]:
                require(x[i] * (1 - 2 * a[i]) > 0, "inward")
                remaining.remove(i)
        moves[power] = x
    return moves, coeffs, d


def check(a, K, stats, example=False, early=False, late=0):
    b = quad(a)
    F = fine_peaks(K)
    limit = min(len(b) // 2, 2 + max(radius(k, F) for k in F))
    moves, coeffs, d = path(b, limit, early, late)
    changes = {}
    for k in F:
        u = slope(b, k, moves[4 if early else 7])
        row = (4 if early else 7, u) if u < 0 else leading(b, moves, k)
        require(row[1] < 0, ("leading", a, k, row))
        changes[k] = row
    stats["fine contacts"] += len(F)
    stats["transfer products"] += sum(
        i % 6 == (3 if late else 5) for i, v in changes.values()
    )
    if a == list(map(int, REVERSED)) and example:
        require(
            late == -1
            and changes[12] == (26, -1)
            and not test(a, K)
            and not test(a, K, True),
            "reverse transfer",
        )
    if not example:
        return
    _, m, J = data(b)
    require(4 * data(a)[1] == m and J == F and endpoints(a, K), "peaks and coverage")
    top = max(i for i, v in changes.values())
    n = len(b) // 2
    den = n * 16**top
    v = [den * x for x in b]
    for s in range(1, len(b)):
        weight = den // n - sum(
            n * 16 ** (top - i) * row.get(s, 0) for i, row in coeffs.items() if i <= top
        )
        require(weight >= 0, "nonnegative ordinary weight")
        for j, u in enumerate(exchange(b, s)):
            v[j] += weight * u
    for j, x in enumerate(b):
        require(
            v[j]
            == den * (1 - x)
            - sum(n * 16 ** (top - i) * u[j] for i, u in moves.items() if i <= top),
            "complement",
        )
    value, at = moved_peak(v, den)
    require(value < Fraction(m, n), "strict improvement")
    require(not qualifies(a, *data(a)[:2]), "earlier hypotheses")
    if a == list(map(int, EXIT)):
        require(
            K == [-4, -1, 1, 4, 5, 6, 7, 8, 9, 11, 13]
            and d == 8
            and changes[28] == (62, -1),
            "exceptional exit",
        )
        y = moves[7]
        z = exchange(b, len(b) - 1 - d)
        require(
            corr(y, z, 28) + corr(z, y, 28) == -1 and slope(b, 28, moves[61]) == 0,
            "decisive cross term",
        )
    if a == list(map(int, RISE)):
        require(marked(a, K, 1) == {1} and changes[36] == (53, -1), "rise")
    if a == list(map(int, LATE)):
        require(
            d == 8
            and changes[40] == (75 if late else 71, -1)
            and changes[39] == (73, -1),
            "transfer product and corrected slope",
        )
    if early:
        require(
            slope(a, 3, exchange(a, 1)) == 1
            and changes[12] == (4, -1)
            and changes[10] == (17, -1),
            "early transfer",
        )
    print(len(a), K, "last degree", top, "at", at)


def main():
    stats = Counter()
    early_stats = Counter()
    late_stats = Counter()
    for word in (EXIT, RISE, LATE, UP, REVERSED):
        a = list(map(int, word))
        _, _, K = data(a)
        sign = -1 if word == REVERSED else 0
        require(test(a, K, word == UP, sign), "example")
        check(a, K, Counter(), True, word == UP, sign)
        if word in (EXIT, LATE):
            other = -1 if word == EXIT else 1
            require(test(a, K, late=other), "third test")
            check(a, K, Counter(), True, late=other)
    for n in range(2, 10):
        for xs in combinations(range(1, 2 * n - 1), n - 2):
            a = [0] * (2 * n)
            for i in (0, *xs, 2 * n - 1):
                a[i] = 1
            if a.index(0) != a[::-1].index(0):
                continue
            stats["equal"] += 1
            c, m, K = data(a)
            passed = test(a, K) or test(a, K, True)
            viable = [s for s in (1, -1) if test(a, K, late=s)]
            if viable:
                late_stats["words"] += 1
                if not passed:
                    late_stats["extra"] += 1
                    late_stats["covered extra"] += int(endpoints(a, K))
                for sign in viable:
                    late_stats["paths"] += 1
                    check(a, K, late_stats, late=sign)
            if test(a, K, True):
                stats["early"] += 1
                if not test(a, K):
                    stats["early only"] += 1
                    stats["covered early only"] += int(endpoints(a, K))
                check(a, K, early_stats, early=True)
            if not test(a, K):
                continue
            stats["words"] += 1
            stats["tied"] += int(any(k + 1 in K for k in K))
            stats["covered and tied"] += int(
                endpoints(a, K) and any(k + 1 in K for k in K)
            )
            stats["outside monotone runs"] += int(not qualifies(a, c, m))
            stats["marked"] += int(any(locally_flat(a, k, a.index(0), K) for k in K))
            check(a, K, stats)
    print(dict(stats), dict(early_stats), dict(late_stats))


if __name__ == "__main__":
    main()
