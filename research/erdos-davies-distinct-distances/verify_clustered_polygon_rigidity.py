"""Check identities underlying the balanced-cluster proof."""

from fractions import Fraction
from math import cos, isclose, pi, sin
from random import Random


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x-y for x, y in zip(a, b))


def main():
    rng = Random(65705)
    comparisons = 0
    for K in range(7, 59):
        e = [(cos(2*pi*i/K), sin(2*pi*i/K)) for i in range(K)]
        tangent = [(-y, x) for x, y in e]
        a = [rng.uniform(-2, 2) for _ in e]
        t = [rng.uniform(-2, 2) for _ in e]
        w = [tuple(ai*x+ti*y for x, y in zip(ei, Ti))
             for ai, ti, ei, Ti in zip(a, t, e, tangent)]
        for k in range(K):
            theta = 2*pi*k/K
            x = [Fraction(j0*j0, 13) for j0 in range(K)]
            def T(y):
                return [y[(l0+k) % K]+y[(l0-k) % K] for l0 in range(K)]
            tt = T(T(x))
            for i in range(K):
                j, l = (i+k) % K, (i-k) % K
                lhs = dot(sub(e[i], e[j]), sub(w[i], w[j]))
                lhs += dot(sub(e[i], e[l]), sub(w[i], w[l]))
                rhs = (1-cos(theta))*(2*a[i]+a[j]+a[l])
                rhs += sin(theta)*(t[j]-t[l])
                assert isclose(lhs, rhs, rel_tol=0, abs_tol=1e-12)
                v = (Fraction(3, 5), Fraction(2, 9))
                assert isclose(dot(v, sub(tangent[j], tangent[l])),
                               -2*sin(theta)*dot(v, e[i]), abs_tol=1e-12)
                z = [1, -1][i % 2]
                forward = sorted([(u-z, u) for u in (-1, 1)])
                backward = sorted([(z-u, u) for u in (-1, 1)])
                both = sorted((s, side, u) for side, arr in
                              [(1, forward), (-1, backward)] for s, u in arr)
                assert [entry[0] for entry in both] == [-2, 0, 0, 2]
                assert both[0][1] != both[-1][1]
                assert both[0][2] == both[-1][2] == -z
                assert tt[i] - 2*x[i] == x[(i+2*k) % K] + x[(i-2*k) % K]
                comparisons += 1
    print(f"{comparisons} index/shift rows passed")


if __name__ == "__main__":
    main()
