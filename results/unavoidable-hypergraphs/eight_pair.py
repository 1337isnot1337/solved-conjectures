"""A closed initial pair in uniformity eight. See eight-pair.md."""

from itertools import combinations
import sys


def check(engine):
    if engine == "z3":
        import z3 as smt
    elif engine == "cvc5":
        import cvc5.pythonic as smt
    else:
        raise SystemExit("Specify z3 or cvc5")

    solver = smt.SolverFor("QF_LRA")
    if engine == "cvc5":
        solver.set("produce-proofs", "true")
        solver.set("check-proofs", "true")
    pts = [1 << i for i in range(6)]
    V = sum(pts)
    w = [smt.Real(f"w{i}") for i in range(V+1)]
    s = smt.Real("s")

    def inc(x, S):
        return w[S+x]-w[S]

    solver.add(w[0] == 0, w[V] < 48+s, s >= 2, 7*s <= 24)
    for i, x in enumerate(pts):
        solver.add(w[x] >= 0, w[x] <= 12-s)
        for y in pts[:i]:
            for A in range(V+1):
                if not A & (x | y):
                    if engine == "z3":
                        solver.add(inc(x, A+y) >= inc(x, A))
                    else:
                        solver.add(w[A+x]+w[A+y] <= w[A]+w[A+x+y])
        A = sum(pts[:i])
        for y in pts[i+1:]:
            solver.add(w[A+x] >= w[A+y])
            solver.add(smt.Implies(w[A+x] == w[A+y], w[V-x] <= w[V-y]))

    count = 0
    for d in pts:
        for B in combinations([x for x in pts if x != d], 2):
            F = d+sum(B)
            for u in pts:
                if u & F:
                    continue
                R = [x for x in pts if not x & (F+u)]
                bad = []
                if engine == "z3":
                    bad.extend([inc(x, d) > 22+s for x in B])
                    bad.extend([inc(u, d) > 12+s, inc(u, F) > 20+s])
                    for x in R:
                        bad.extend([inc(x, d) > 12, inc(x, F) > 20,
                                    inc(x, F+u) > 30])
                else:
                    order = (d, *B, u, *R)
                    rates = (0, 8, 0, 10, s, 0)
                    for i in (1, 3, 4):
                        for j in range(i, 6):
                            cost = inc(order[j], sum(order[:i])) + sum(rates[i:j+1])
                            bad.append(cost > 30+s)
                solver.add(smt.Or(*bad))
                count += 1

    if count != 180:
        raise RuntimeError(count)
    answer = solver.check()
    print(engine, count, answer, flush=True)
    if answer != smt.unsat:
        raise RuntimeError("Could not rule out a failed order")


if __name__ == "__main__":
    check(sys.argv[1])
