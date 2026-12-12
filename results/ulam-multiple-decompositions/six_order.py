"""Exact checks for the two-fixed-position order in uniformity six."""

from itertools import permutations
import sys


def verify(smt):
    solver = smt.SolverFor("QF_LRA")
    if smt.__name__.startswith("cvc5"):
        solver.set("produce-proofs", "true")
        solver.set("check-proofs", "true")
    Q = smt.Q
    x = smt.Real("x")
    eta = Q(1, 62500)
    T = 5+(1-eta)*x
    Z = 25+x
    b = (19-T)/3
    rates = (0, 0, b, b, b, 0)
    solver.add(4*T >= Z, x <= Q(501, 100))

    # Sort by nonincreasing terminal increment.
    V = 63
    w = [smt.Real(f"w{m}") for m in range(V+1)]
    points = [1 << i for i in range(6)]
    solver.add(w[0] == 0, w[V] == Z)
    for y in points:
        solver.add(w[y] >= 0, w[V]-w[V-y] <= 19)
        if y > 1:
            solver.add(w[V-y] >= w[V-y//2])
        for z in points:
            if z >= y:
                continue
            for m in range(V+1):
                if not m & (y | z):
                    solver.add(w[m+y]+w[m+z] <= w[m]+w[m+y+z])

    # A failed order has a violation starting at a positive rate.
    # Swapping the last two positions or the first two positions
    # does not affect this test.
    for p in permutations(points):
        if p[-1] < p[-2] or p[0] > p[1]:
            continue
        failures = []
        for j, y in enumerate(p):
            for i in range(j+1):
                if isinstance(rates[i], int):  # zero rate
                    continue
                prefix = sum(p[:i])
                failures.append(w[prefix+y]-w[prefix]+sum(rates[i:j+1]) > 19)
        solver.add(smt.Or(*failures))

    result = solver.check()
    print(smt.__name__, result, flush=True)
    if result != smt.unsat:
        raise RuntimeError("failed to rule out an unsuitable profile")


if __name__ == "__main__":
    if sys.argv[1:] == ["z3"]:
        import z3 as backend
    elif sys.argv[1:] == ["cvc5"]:
        import cvc5.pythonic as backend
    else:
        raise SystemExit("Specify z3 or cvc5")
    verify(backend)
