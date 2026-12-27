"""Verify all crossings needed for frozen degree 100 at widths 1 and 6."""
from bisect import bisect_left
from collections import Counter
from functools import cache
from itertools import product
from math import factorial, prod
import sys

from hn import check


def hooks(shape):
    return tuple(width-j + sum(v > j for v in shape[i+1:])
                 for i, width in enumerate(shape) for j in range(width))


def powers(shape):
    return tuple(j for c in shape for j in range(1, c+1))


def counts(parts, limit):
    """Coefficients of (1-z) / prod(1-z^j) through the limit."""
    coeff = [1] + [0]*limit
    factors = list(parts)
    factors.remove(1)
    for j in factors:
        for i in range(j, limit+1):
            coeff[i] += coeff[i-j]
    return coeff


def threshold(A, B):
    """Sufficient integer cutoff from the hook extension, inequality (4)."""
    L, M = (A, A), (B+1, B, B-1)
    N, m = 2*A+3*B-2, A+B-2
    left = 2 * factorial(m) * factorial(A) * factorial(B)
    right = (3*A*B)**m * factorial(N) * prod(hooks(L)+hooks(M))
    width = min(2*A, 3*B) - int(2*A == 3*B)
    offset = sum(x*x//4 for x in L+M) + 1
    k = offset//width + 1
    while left * (k*width-offset)**N < right * k**m:
        k += 1
    return k


def split(shape):
    for inside in product(*(range(x+1) for x in shape)):
        outside = tuple(x-y for x, y in zip(shape, inside))
        yield sum(inside), sum(x*y for x, y in zip(inside, outside)), inside+outside


def cuts(A, B):
    sinks = list(split((B+1, B, B-1)))
    for u, ex, xs in split((A, A)):
        if u:
            for w, ey, ys in sinks:
                if w and 3*B*u + 2*A*w >= 6*A*B:
                    yield u*w, ex+ey, tuple(sorted(xs+ys))


def reflection(A, B, k):
    while A >= 2 and B >= 2:
        if 2*A > 3*k*B:
            A = 3*k*B-A
        elif B > k*A:
            B = 2*k*A-B
        else:
            break
    return A, B


@cache
def needed(A, B):
    """Only finitely many k for which the inequalities do not certify RW."""
    K = threshold(A, B)
    data = list(cuts(A, B))
    U = counts(powers((A, B)), 3*K*A*B)
    V = [0] + counts(hooks((A, A))+hooks((B+1, B, B-1)), 3*K*A*B)
    # V[i] uses excess i. Every C below is at most k*min(2A,3B)
    # from a cut with one vertex and the whole opposite side.
    pending = []
    for k in range(1, K):
        if reflection(A, B, k) != (A, B):
            continue
        n = 3*k*A*B-A*A-3*B*B//2
        if n < 0:
            continue
        C = min(k*uw-loss for uw, loss, _ in data)
        if C < 1:
            pending.append(k)
            continue
        if C >= n or 2*V[C] >= U[n]:
            continue
        cap = min(n, max(C+60, bisect_left(V, 2*U[n])))
        lower = V[:cap+1]
        terms = Counter((k*uw-loss, parts) for uw, loss, parts in data
                        if k*uw-loss < cap)
        for (cost, parts), freq in terms.items():
            for j, count in enumerate(counts(powers(parts), cap-cost-1)):
                lower[j+1+cost] -= freq*count
        for i in range(1, cap+1):
            lower[i] = max(lower[i], lower[i-1])
        odd = 2*n < 6*k*A*B-2*A*A-3*B*B+1
        for t in range(C+1, n+1):
            after = t-1 if t == n and not odd else min(t+1, n)
            if 2*lower[min(t, cap)] + lower[min(after, cap)] < U[t]:
                pending.append(k)
                break
    return frozenset(pending)


def cases():
    # A width-two letter costs at least 2A+9B in total, with 3 not dividing A.
    # A width-three letter costs at least 8A+3B, with B odd.
    for A in range(2, 46//2+1):
        for B in range(2, 55//3+1):
            if A % 3 and 2*A + 9*B < 46:
                yield A, B, 2
            if B % 2 and 8*A + 3*B < 55:
                yield A, B, 3


def run(screen_only):
    exact = set()
    total = 0
    for A, B, p in cases():
        K = threshold(A, B)
        for k in range(1, K):
            X, Y = reflection(A, B, k)
            total += 1
            if X >= 2 and Y >= 2 and k in needed(X, Y):
                exact.add((X, Y, k, p))
        print("case", A, B, p, "cutoff", K, flush=True)
    print("below threshold", total)
    print("exact", len(exact), sorted(exact), flush=True)
    if screen_only:
        return
    for A, B, k, p in sorted(exact):
        r = check(2*A, 3*B, k, p)
        print("passed", A, B, k, p, "coefficients", len(r), "peak", max(r), flush=True)
    print("Verified through total degree 100.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so all checks are active.")
    run("--screen" in sys.argv)
