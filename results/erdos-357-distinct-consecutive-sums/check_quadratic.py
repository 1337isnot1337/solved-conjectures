"""Check the planned cubic marks using exact floors, including an old prefix."""

from itertools import pairwise, combinations
from math import isqrt
from random import Random


def center(i, weights, den):
    # F(i) = 100 i^3 + (a + b sqrt(i))/den.
    a = b = 0
    for k in range(isqrt(i), isqrt(i) + 2):
        h = 1 - i - k*k
        c = i*i*weights[k]
        a += c*(h*h + 4*k*k*i)
        b += c*4*k*h
    v = b*b*i
    radical = isqrt(v)
    if b < 0:
        radical = -radical - (radical*radical != v)
    return 100*i**3 + (a + radical)//den


def check(n, t, weights):
    den = 2**16
    z = [center(i, weights, den) for i in range(n + 1)]
    gaps = [y - x for x, y in pairwise(z)]
    for i, (x, y) in enumerate(pairwise(gaps), 1):
        assert 90*i*i - 1 <= x <= 310*i*i + 1
        assert 500*i - 2 <= y - x <= 700*i + 2
    for k in range(isqrt(n)+1):
        assert z[k*k] == 100*k**6 + k**4*weights[k]//den

    # Use A = 2 only for this finite experiment. Start with terms 1 and 2.
    marks = [2*z[t] + x for x in (-3, -2, 0)]
    indices = [t]*len(marks)
    diffs = {marks[j] - marks[i]: (i, j)
             for i, j in combinations(range(len(marks)), 2)}
    rejected = 0
    previous_gap = 2
    for m in range(t + 1, n + 1):
        for u in range(2*m):
            y = 2*z[m] + u
            for k, old in enumerate(marks):
                pair = diffs.get(y - old)
                if pair is not None:
                    i, j = pair
                    # Check cancellation and the rounded necessary hit window.
                    a, b, c = sorted((indices[i], indices[j], indices[k]))
                    assert a < b <= c < m
                    assert abs(z[b] + z[c] - z[a] - z[m]) <= 8*m + 2
                    rejected += 1
                    break
            else:
                assert y - marks[-1] > previous_gap
                previous_gap = y - marks[-1]
                for k, old in enumerate(marks):
                    diffs[y - old] = k, len(marks)
                indices.append(m)
                marks.append(y)
                break
        else:
            raise AssertionError("finite test exhausted a list")
    assert len(diffs) == len(marks)*(len(marks)-1)//2
    return len(marks)-1, len(diffs), rejected


if __name__ == "__main__":
    rng = Random(357)
    n = 512
    size = isqrt(n) + 2
    print("terms, distinct sums, rejections")
    print("rational mesh", check(n, 8, [rng.randrange(65537) for _ in range(size)]))
    # Include 1^3 + 12^3 = 9^3 + 10^3 to force a collision before offsetting.
    run = check(n, 1, [0]*size)
    assert run[2] > 0
    print("unperturbed", run)
