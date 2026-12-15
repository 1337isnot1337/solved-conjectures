"""Finite checks for the cut perturbation, shortening and reservation estimates.

Run with python3 results/gnrs-edge-sums/check.py. No graph sampling or floating point.
"""
from itertools import product


def centered_bits(n=8):
    # R=1. All laws of (Y_x,Y_y) on the grid of denominator n,
    # lengths l/n, increasing heights b/n and weights x/n, y/n.
    # z counts outcomes with two ones, f forward and r reverse.
    count = 0
    for l in range(1, n + 1):
        for b in range(l + 1):
            for r in range((l - b) // 2 + 1):
                for f in range(l - r + 1):
                    for z in range(n - r - f + 1):
                        p, q = r + z, f + z
                        for x in range(n + 1):
                            for y in range(max(0, x - l), min(n, x + l) + 1):
                                # Each signed jump has denominator 8 n^2.
                                base = 8*n*b + x*p - y*q
                                distance = ((n-r-f-z)*abs(base)
                                            + r*abs(base - n*x)
                                            + f*abs(base + n*y)
                                            + z*abs(base + n*(y-x)))
                                assert 8*n*n*b <= distance <= 8*n*n*l
                                if max(x, y) >= 8*l:
                                    assert 2*distance >= n*max(x, y)*(r+f)
                                count += 1
    return count


def shortening():
    # Vertex order s,t,x,y. Each integral six-tuple is tested
    # as a four-point metric, not as a vector of graph edge weights.
    count = 0
    for st, sx, sy, tx, ty, xy in product(range(1, 6), repeat=6):
        triangles = ((st, sx, tx), (st, sy, ty), (sx, sy, xy), (tx, ty, xy))
        if any(2*max(t) > sum(t) for t in triangles):
            continue
        for w in range(st+1):
            shortened = min(xy, sx+w+ty, tx+w+sy)
            assert min(xy, min(sx, tx)+min(sy, ty)) <= shortened <= xy
            if 8*max(min(sx, tx), min(sy, ty)) < xy:
                assert 4*abs(st-xy) < xy
            count += 1
    return count


def particles():
    # Twice the slack in a one-index update, and the maximum number
    # of protected successor entries in the finite gap argument.
    for k in range(2, 33):
        n = 2*k*k+2
        assert n > 2*k*(k-1)
        N = 2*(n+1)+2
        for j in range(1, N):
            assert 2*j*(N-j) - (j-1)*(N-j+1) - (j+1)*(N-j-1) == 2


if __name__ == "__main__":
    particles()
    print(f"{centered_bits()} binary tests, {shortening()} shortening tests")
