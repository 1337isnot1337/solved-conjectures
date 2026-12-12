"""Exact checks for the four order assertions in uniformity six."""

from itertools import permutations
import sys


def verify(smt, case):
    solver = smt.SolverFor("QF_LRA")
    if smt.__name__.startswith("cvc5"):
        solver.set("produce-proofs", "true")
        solver.set("check-proofs", "true")
    Q = smt.Q
    x = smt.Real("x")
    eta = Q(1, 62500)
    T = 5+(1-eta)*x
    Z = 25+x
    a = 4-Q(1, 40)
    b = (19-T-a)/3
    if case == "fixed":
        b = (19-T)/3
        rates = (0, 0, b, b, b, 0)
        solver.add(4*T >= Z, x <= Q(501, 100))
    else:
        rates = (a, 0, b, b, b, 0) if case == "moderate" else (0, a, b, b, b, 0)
        solver.add(x >= 0, 4*T <= Z)

    # In the fixed case sort by terminal increment. Otherwise sort by
    # singleton weight so the first position attains the maximum.
    V = 63
    w = [smt.Real(f"w{m}") for m in range(V+1)]
    points = [1 << i for i in range(6)]
    solver.add(w[0] == 0, w[V] == Z)
    for y in points:
        solver.add(w[y] >= 0, w[V]-w[V-y] <= 19)
        if y > 1:
            if case == "fixed":
                solver.add(w[V-y] >= w[V-y//2])
            else:
                solver.add(w[y] <= w[y//2])
        for z in points:
            if z >= y:
                continue
            for m in range(V+1):
                if not m & (y | z):
                    solver.add(w[m+y]+w[m+z] <= w[m]+w[m+y+z])
    if case == "moderate":
        solver.add(w[1] <= 19-a)
    elif case == "large":
        solver.add(w[1] >= 19-a)
    elif case == "small":
        solver.add(w[1] <= (3+eta)*x)
    else:
        assert case == "fixed"

    # A failed order has a violation starting at a positive rate.
    # Swapping the last two positions, or the first two when both
    # rates are zero, does not affect this test.
    for p in permutations(points):
        if p[-1] < p[-2] or (case == "fixed" and p[0] > p[1]):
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
    print(smt.__name__, case, result, flush=True)
    if result != smt.unsat:
        raise RuntimeError("failed to rule out an unsuitable profile")


if __name__ == "__main__":
    if sys.argv[1:] == ["z3"]:
        import z3 as backend
    elif sys.argv[1:] == ["cvc5"]:
        import cvc5.pythonic as backend
    else:
        raise SystemExit("Specify z3 or cvc5")
    for name in ("fixed", "moderate", "small", "large"):
        verify(backend, name)
