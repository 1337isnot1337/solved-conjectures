"""Exact checks of the cyclic slope recurrence and end correction."""

import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_cyclic_propagation import corr, endpoint_counts, exchange, require, slope
from check_cyclic_timing import setup
from check_end_depths import data, exact_move


def cyclic(a, s):
    return [x + y for x, y in zip(exchange(a, s), exchange(a, len(a) - s))]


def rows(a, K):
    """Record the mark, first index and first nonzero value at every contact."""
    n = len(a) // 2
    columns = {}
    result = {}
    for k in K:
        j = abs(k)
        h = 1 + (a[-1 - j] - a[j]) * (1 if k > 0 else -1)
        for s in range(1, n + 1):
            if s not in columns:
                columns[s] = cyclic(a, s)
            y = slope(a, k, columns[s])
            if y:
                break
        result[k] = h, s, y
    return result


def recurrence(a, m, K, R):
    L = len(a)
    for k, (h, _, _) in R.items():
        if h:
            continue
        j = abs(k)
        red = a if k > 0 else [1 - v for v in a]
        blue = [1 - v for v in red]
        H = [0]
        for s in range(1, j + 1):
            H.append(
                2 * (m - corr(red, blue, j - s))
                + sum(
                    red[i] * blue[j - s + i] + blue[-1 - i] * red[L - 1 - j + s - i]
                    for i in range(s)
                )
            )
            y = slope(red, j, cyclic(red, s))
            if s == 1:
                pred = -H[1] - 2 * (m - corr(red, blue, j + 1))
            elif j + 1 < L and (k + (1 if k > 0 else -1)) in K:
                pred = slope(red, j + 1, cyclic(red, s - 1)) + H[s - 2] - H[s]
            else:
                continue
            require(pred == y, ("boundary recurrence", a, k, s))


def correction(a, K):
    n = len(a) // 2
    T = exchange(a, 2 * n - 1)
    U = [cyclic(a, s) for s in range(1, n + 1)]
    zero = (0,) * n
    lower = (-1,) + zero[1:]
    upper = None
    for k in K:
        y = slope(a, k, T)
        poly = tuple(slope(a, k, v) for v in U)
        if not y:
            if poly >= zero:
                return "fixed", k, poly
        else:
            bound = tuple(-F(x, y) for x in poly)
            if y < 0:
                lower = max(bound, lower)
            elif upper is None or bound < upper:
                upper = bound
    return ("gap" if upper is not None and upper <= lower else "ok"), lower, upper


A = "10100001001111101111001000"
B = "10000111111111000011001000"
C = "10000011111111100110010000"
D = "10000011111111011000110000"
E = "101100001110"
WORD_F = "1100001000111110"


def example(w):
    a = list(map(int, w))
    n = len(a) // 2
    _, _, m, P, N = data(a)
    K = sorted(P + [-j for j in N])
    require(endpoint_counts(a, K) == (n, n) and not setup(a), "coverage")
    R = rows(a, K)
    recurrence(a, m, K, R)
    flag, low, high = correction(a, K)
    if w in (A, B, C, D):
        require(low[0] == high[0] == 0, "only equal weights")
    if w == A:
        require(R[-10] == (2, 2, -2) and R[-9] == (0, 3, -5), "propagation")
    if w == B:
        require(R[6] == (1, 5, -4) and R[10] == (0, 3, -3), "long run")
    if w == C:
        require(low[1] == 1 and high[1] == 2 and R[11] == (1, 2, 1), "repair")
    if w == D:
        require(flag == "gap" and low[1] == 1 and high[1] == F(1, 2), "gap")
    if w == E:
        require(low[:2] == (-1, 0) and high[:2] == (-1, 4), "zero initial weight")
    if w == WORD_F:
        require(flag == "fixed" and low == -5 and high[:2] == (0, 2), "fixed")
    t = F(1, 16)
    weights = Counter()
    if w in (D, WORD_F):
        weights[4] = weights[2 * n - 4] = 1
    else:
        require(flag == "ok", "strict bounds")
        for s in range(1, n + 1):
            weights[s] += t ** (s - 1)
            weights[2 * n - s] += t ** (s - 1)
        weights[2 * n - 1] += {C: 3 * t / 2, E: -1 + 2 * t}.get(w, 0)
    scale = 16**n
    coeff = {i: int(v * scale) for i, v in weights.items()}
    require(all(v * scale == coeff[i] >= 0 for i, v in weights.items()), "weights")
    v = [
        sum(c * u for c, u in zip(coeff.values(), row))
        for row in zip(*(exchange(a, i) for i in coeff))
    ]
    require(max(slope(a, k, v) for k in K) < 0, "strict slopes")
    peak, knots = exact_move(a, coeff, scale * 16**6)
    require(peak < F(m, n), "full peak")
    print(w, "new peak lags", knots)


def small_sum(a, K):
    n = len(a) // 2
    col = [cyclic(a, s) for s in range(1, n + 1)]
    ar = [tuple(slope(a, k, v) for k in K) for v in col]
    for d in range(1, 5):
        for q in combinations_with_replacement(ar, d):
            if max(map(sum, zip(*q))) < 0:
                return d
    raise ValueError(("no short sum", a))


def sample():
    counts = Counter()
    bounds = Counter()
    for n in range(1, 11):
        for red in combinations(range(1, 2 * n), n - 1):
            a = [int(i == 0 or i in red) for i in range(2 * n)]
            _, _, m, P, N = data(a)
            K = sorted(P + [-j for j in N])
            R = rows(a, K)
            if n <= 6:
                recurrence(a, m, K, R)
            ok = all(y < 0 for h, s, y in R.values() if h)
            require(ok == all(y < 0 for h, s, y in R.values()), "reduction")
            d = 0 if ok else small_sum(a, K)
            counts["matching" if a[-1] else "opposite", d] += 1
            if ok:
                for k, (h, s, y) in R.items():
                    if h:
                        continue
                    step = 1 if k > 0 else -1
                    nxt = k + step
                    require(s <= (1 + R[nxt][1] if nxt in R else 1), "propagation")
                    require(all(k - i * step in R for i in range(1, s)), "inward")
            if not a[-1] and not setup(a):
                flag, low, high = correction(a, K)
                if all(s > 1 or y < 0 for h, s, y in R.values()):
                    require(
                        ok
                        and flag == "ok"
                        and low[0] == high[0] == 0
                        and endpoint_counts(a, K) == (n, n)
                        and max(s for h, s, y in R.values() if h) == 2,
                        "only equal weights",
                    )
                    bounds["equal"] += 1
                else:
                    bounds[flag] += 1
                    require(d in (1, 2), "one or two cyclic columns")
    require(
        counts
        == {
            ("opposite", 0): 65468,
            ("opposite", 1): 545,
            ("opposite", 2): 184,
            ("matching", 0): 56497,
            ("matching", 1): 2259,
            ("matching", 2): 505,
            ("matching", 3): 10,
            ("matching", 4): 8,
        },
        counts,
    )
    require(bounds == {"equal": 6, "ok": 567, "fixed": 56, "gap": 70}, bounds)
    print(counts)
    print(bounds)


if __name__ == "__main__":
    for w in (A, B, C, D, E, WORD_F):
        example(w)
    sample()
