"""Check every placement of the polynomial blocks in eight-upper.md."""

from itertools import combinations

import z3 as z


def maximum(a, b):
    return z.If(a >= b, a, b)


def check(first, last, s):
    # Scale all entries by 1200. Use the suffix bounds of the prefix lemma.
    d = z.Real("d")
    H, B = 400+d, 100+d
    S = s(d)
    U = S-d
    Q = maximum(0, (3*d-S)/2)
    V = maximum(0, 3*d-2*U)
    x, y, a, w = z.Reals("x y z w")
    rates = [0, 0, x, y, a, w, 0, 0]
    pts = tuple(range(8))
    tests = [
        ([d, d, d], []),  # See below for the equivalent singleton bound.
        ([S, 2*Q, 0], []),
        ([S, Q, Q], []),
        ([S, 3*Q/2, Q/2], []),
        ([U, U, V], []),
    ]
    if last <= 120:
        tests += [
            ([S, S, U, U], []),
            ([H, H, H, 0], [H, H, H, 0]),
            ([S, S, S, B-3*d/2], []),
            ([H, H, 2*d, d/2], [H, H, H, d/2]),
        ]

    def place(block, positions):
        if not positions:
            return z.BoolVal(True)
        end = positions[-1]+1
        starts = [0]+[j+1 for j in positions[:-1]]
        return z.And(*[sum(rates[i:end]) <= g for i, g in zip(starts, block)])

    budget = z.SolverFor("QF_LRA")
    bad = z.SolverFor("QF_LRA")
    for solver in (budget, bad):
        solver.add(d >= first, d <= last)
    bad.add(x >= 0, y >= 0, a >= 0, w >= 0, sum(rates) > S)
    for j in range(1, 8):
        bad.add(sum(rates[j:]) <= maximum(0, H-z.Q(1200, 8-j)))

    illegal = []
    count = 0
    for left, right in tests:
        for block in (left, right):
            if block:
                illegal += [block[0] > H, block[-1] < 0]
                illegal += [a < b for a, b in zip(block, block[1:])]
        illegal.append((len(left)+len(right))*H-sum(left+right) > 1200)
        # With constant entries d, (2) requires precisely that the prefix
        # through the last distinguished position have total rate at most d.
        # This is also the condition for three singleton tests in one host.
        choices = []
        for positions in combinations(pts, len(left)):
            rest = [i for i in pts if i not in positions] if right else []
            choices.append(z.And(place(left, positions), place(right, rest)))
        bad.add(z.Or(*choices))
        count += len(choices)
    budget.add(z.Or(*illegal))
    for name, solver in (("illegal test", budget), ("excess rate", bad)):
        answer = solver.check()
        print(first, last, name, count, answer, flush=True)
        if answer != z.unsat:
            raise RuntimeError(solver.model() if answer == z.sat else answer)


if __name__ == "__main__":
    check(0, 120, lambda d: 100+3*d/2)
    check(120, 140, lambda d: 160+d)
    check(140, 200, lambda d: 15*d/7)
