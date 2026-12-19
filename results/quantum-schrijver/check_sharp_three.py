"""Check the three-matrix trace identities exactly. Python 3.10+."""

from fractions import Fraction as Q
from math import prod
from pathlib import Path
from random import Random
import runpy

# Use the same integer-pair matrix operations as the nearby Bethe checker.
lib = runpy.run_path(str(Path(__file__).with_name("check_bounds.py")))
conj, scale, total = (lib[key] for key in ("conj", "scale", "total"))
check, det, discriminant, eye, plus, times = (
    lib[key] for key in ("check", "det", "discriminant", "eye", "plus", "times")
)
idx = range(3)


def trace(a):
    return total(a[i][i] for i in idx)


def trace_of(*args):
    a = args[0]
    for b in args[1:]:
        a = times(a, b)
    return trace(a)


def adj(a):
    return [[scale((-1)**(i+j), det([[a[u][v] for v in idx if v != i]
                                     for u in idx if u != j]))
             for j in idx] for i in idx]


def sample(rng):
    # d = 144. After offset by 48 I the three matrices are strictly
    # diagonally dominant, even for the sum of two perturbations.
    def perturb():
        x = eye(3, 0)
        for i in (0, 1):
            x[i][i] = (rng.randrange(-4, 5), 0)
        x[2][2] = scale(-1, trace(x))
        for i in idx:
            for j in range(i):
                x[i][j] = (rng.randrange(-4, 5), rng.randrange(-4, 5))
                x[j][i] = conj(x[i][j])
        return x

    x, y = perturb(), perturb()
    unit = eye(3, 48)
    return [plus(unit, x), plus(unit, y), plus(unit, plus(x, y), -1)], 144


def verify(a, d):
    check(plus(plus(a[0], a[1]), a[2]) == eye(3, d), "sum")
    q, s, r, m = [], [], [], []
    for x in a:
        check(trace(x) == (d, 0), "trace")
        check(all(x[i][j] == conj(x[j][i]) for i in idx for j in idx), "Hermitian")
        for mask in range(1, 8):
            ids = [i for i in idx if mask >> i & 1]
            minor = det([[x[i][j] for i in ids] for j in ids])
            check(minor[1] == 0 and minor[0] >= 0, "PSD")
        y = plus(eye(3, d), x, -1)
        q.append(det(y)[0])
        check(q[-1] > 0, "denominator")
        s.append(Q(det(x)[0], q[-1]))
        r.append(plus(eye(3, 0), adj(x), Q(d, q[-1])))
        m.append(plus(eye(3, 0), times(x, y), d))
        check(trace(r[-1]) == (1+s[-1], 0), "adjugate trace")
        check(times(x, r[-1]) == eye(3, d*s[-1]), "adjugate product")
        check(plus(eye(3, q[-1]*(1+s[-1])), r[-1], -q[-1]) == m[-1], "complement")
    t, imaginary = trace_of(*r)
    ratio = discriminant(m, 1) / prod(q)
    check(ratio == 2*prod(1+x for x in s)-2*t, "ratio")
    g, im = scale(Q(1, d**3), trace_of(r[0], a[2], r[1], a[0], r[2], a[1]))
    pairs = sum(s[i]*trace_of(r[i-2], r[i-1])[0] for i in idx)
    check((g, im) == (t-pairs+3*prod(s), imaginary), "cyclic trace")
    check(64*(g*g+im*im) <= prod((1-2*x)**2 for x in s), "norm estimate")
    check(ratio >= Q(7, 4) + sum(s)/8 + 4*prod(s), "lower bound")
    return ratio, imaginary != 0


def main():
    rng = Random(1708)
    nonreal = sum(verify(*sample(rng))[1] for _ in range(24))
    for h in (1, 2, 4, 15, 100, 10000):
        a = []
        for i in idx:
            u = [h if i == j else 1 for j in idx]
            v = [0, 1, -1]
            v = v[-i:] + v[:-i]
            a.append([[(u[j]*u[k] + (2*h+1)*v[j]*v[k], 0)
                       for k in idx] for j in idx])
        q, _ = verify(a, (h+2)**2)
        check(q == 2-2*Q(h*h-4*h, 2*h*h+4)**3, "sharp family")

    def diagonal(*v):
        return [[(v[i] if i == j else 0, 0) for j in idx] for i in idx]

    # Respectively one and two singular matrices.
    verify([diagonal(0, 2, 2), diagonal(2, 1, 1), diagonal(2, 1, 1)], 4)
    verify([diagonal(0, 2, 2), diagonal(1, 1, 2), diagonal(3, 1, 0)], 4)
    print("24 complex triples passed,", nonreal, "with nonreal cyclic trace")
    print("6 sharp-family and 2 mixed-rank triples passed")


if __name__ == "__main__":
    main()
