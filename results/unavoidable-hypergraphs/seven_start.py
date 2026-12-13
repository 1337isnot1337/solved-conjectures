"""Exact check for a smallest closure of size three in seven-start.md."""

from itertools import combinations
import sys


def check(engine, case):
    if engine == "z3":
        import z3 as smt
    elif engine == "cvc5":
        import cvc5.pythonic as smt
    else:
        raise SystemExit("Specify z3 or cvc5")

    pts = [1 << i for i in range(7)]
    V = sum(pts)
    C = sum(pts[:3])
    w = [smt.Real(f"w{i}") for i in range(V+1)]
    solver = smt.SolverFor("QF_LRA")
    if engine == "cvc5":
        solver.set("produce-proofs", "true")
        solver.set("check-proofs", "true")

    def inc(x, A):
        return w[A+x]-w[A]

    def outgoing(F, x):
        return smt.Or(*[inc(y, F+x) > 40 for y in pts if not y & (F+x)])

    solver.add(w[0] == 0, w[V] <= 120)
    for i, x in enumerate(pts):
        solver.add(w[x] >= 0)
        for y in pts[:i]:
            for A in range(V+1):
                if not A & (x | y):
                    if engine == "z3":
                        solver.add(inc(x, A+y) >= inc(x, A))
                    else:
                        solver.add(w[A+x]+w[A+y] <= w[A]+w[A+x+y])

    solver.add(w[1] >= w[2], w[2] >= w[4])
    for x in pts[:3]:
        solver.add(inc(x, C-x) > 24)
    solver.add(w[C] < 40)
    a, b, c, d = pts[3:]
    solver.add(inc(b, C+a) > 40)
    if case == "path":
        # The fourth point has been conditioned on and replaced by a dummy.
        solver.add(inc(c, C+b) > 40)
        for x in (a, b, c):
            solver.add(inc(x, C) <= 46)
        for S in range(d):
            solver.add(w[S+d] == w[S])
    else:
        solver.add(inc(a, C+b) > 40, inc(d, C+c) > 40, inc(c, C+d) > 40)
        for x in (a, b, c, d):
            solver.add(inc(x, C) < 16)
        solver.add(w[a] >= w[b], w[c] >= w[d], w[a] >= w[c])

    count = 0
    for pair in combinations(pts, 2):
        A = sum(pair)
        left = [x for x in pts if x not in pair]
        high = smt.Or(*[inc(x, A) > 45 for x in left])
        failures = [high]
        for x in left:
            F = A+x
            failures.append(smt.And(inc(x, A) > 24, w[F] < 40,
                                    *[outgoing(F, t) for t in left if t != x]))
        for x, y in combinations(left, 2):
            F = A+x+y
            bad = smt.Or(*[inc(i, F) > 40 for i in left if i not in (x, y)])
            failures.append(smt.And(inc(x, A) > 24, inc(y, A) > 24, bad))
        for Y in combinations(left, 3):
            failures.append(smt.And(*[inc(y, A) > 24 for y in Y]))
        solver.add(smt.Or(*failures))
        if engine == "cvc5":
            for Y in combinations(left, 3):
                solver.add(smt.Or(high, *[inc(y, A) > 24 for y in Y],
                                  *[inc(y, V-sum(Y)) > 40 for y in Y]))
        count += 1

    if count != 21:
        raise RuntimeError(count)
    answer = solver.check()
    print(engine, case, count, answer, flush=True)
    if answer != smt.unsat:
        raise RuntimeError("Could not rule out a counterexample")


if __name__ == "__main__":
    for case in ("disjoint", "path"):
        check(sys.argv[1], case)
