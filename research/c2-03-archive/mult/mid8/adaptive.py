"""Symbolic audit of the adaptive triple tests, ignoring constant factors."""

from itertools import combinations, permutations

import z3 as z


def upper():
    d, m = z.Reals("d m")
    h = 400+d
    k4, k3 = h-300, h-240
    first = z.If(k4+d/2 <= k3, k4+d/2, k3)
    last = d+2*k4/3
    target = z.If(first >= last, first, last)
    r = z.If(3*d > target, (3*d-target)/2, 0)
    p = [0, 0, 0]+[z.Real(f"p{i}") for i in range(3, 9)]
    s = z.SolverFor("QF_LRA")
    s.add(0 <= d, d <= 200, 0 <= m, m <= d, p[3] <= m)
    s.add(*(p[i] >= p[i-1] for i in range(3, 9)))
    s.add(p[8] <= p[4]+k4, p[8] <= p[5]+d, p[8] == p[6])
    tests = []

    def legal(test):
        tests.append(test)

    legal(z.And(target >= 2*d, 2*r <= d, r+k4 <= target, target <= h-200))
    legal(z.And(z.Implies(d <= 120, target == k4+d/2),
                z.Implies(z.And(d >= 120, d <= 140), target == k3),
                z.Implies(d >= 140, target == last)))
    common = []
    big = []

    def symmetric(dest, condition, a, b, c, max_fixed):
        legal(z.Implies(condition, z.And(a >= b, b >= c, c >= 0, a+b+c >= 3*d)))
        choices = []
        for i, j, k in combinations(range(1, 9), 3):
            if int(i <= 2)+int(j <= 2) <= max_fixed:
                choices.append(z.And(p[k] <= a, p[k]-p[i] <= b, p[k]-p[j] <= c))
        dest.append(z.Or(choices))

    def nested(condition, b, c):
        legal(z.Implies(condition, z.And(0 <= b, b <= c, c <= m,
                                        2*r <= b+c, b+c <= d)))
        choices = []
        for i, j, k in permutations(range(3, 9), 3):
            # Once a descendant is fixed its ancestor has boundedly many values.
            choices.append(z.And(p[i] <= target, p[i] <= p[j], p[j] <= p[k],
                                 p[j]-p[i] <= b, p[k]-p[j] <= c))
        big.append(z.Implies(condition, z.Or(choices)))

    symmetric(common, True, 3*d-2*m, m, m, 0)
    symmetric(common, True, target, 2*r, 0, 1)
    small = []
    symmetric(small, m <= r, target, 2*r-m, m, 1)
    symmetric(big, m >= r, target, m, z.If(2*r > m, 2*r-m, 0), 0)
    symmetric(big, m >= r, target, r, r, 0)
    nested(m >= r, z.If(2*r > m, 2*r-m, 0), m)
    nested(z.And(m >= r, 4*m >= 3*d), 2*d-2*m, 2*m-d)
    s.push()
    s.add(z.Not(z.And(*tests)))
    result = s.check()
    print("parameter violation", len(tests), result, flush=True)
    if result != z.unsat:
        raise RuntimeError(s.model())
    s.pop()
    s.add(*common, p[8] > target)
    for name, condition, extra in (("small", m <= r, small), ("large", m >= r, big)):
        s.push()
        s.add(condition, *extra)
        result = s.check()
        print("excess prefix count", name, result, flush=True)
        if result != z.unsat:
            raise RuntimeError(s.model())
        s.pop()


if __name__ == "__main__":
    upper()
