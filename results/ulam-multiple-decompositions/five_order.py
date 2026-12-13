"""Exact linear-real-arithmetic checks of the three five-position order assertions.

Run with 'z3' (z3-solver 5.5.0.0) or 'cvc5' (cvc5 1.5.0).
"""

from itertools import permutations
import sys


def verify(smt, case):
    s = smt.SolverFor("QF_LRA")
    if smt.__name__.startswith("cvc5"):
        s.set("produce-proofs", "true")
        s.set("check-proofs", "true")

    x = smt.Real("x")
    Q = smt.Q
    s.add(x >= 0, x <= Q(201, 100))
    a = 2 - x / 3
    h = 7 - Q(99, 100)*x
    b = h - 2*a
    rates = (a, 0, b, a, 0) if case == "moderate" else (0, a, b, a, 0)

    # A set is the bit mask of its positions. Name them in decreasing
    # singleton order, so the maximum singleton weight is w[1].
    w = [smt.Real(f"w{m}") for m in range(32)]
    points = (1, 2, 4, 8, 16)
    s.add(w[0] == 0, w[31] == 16+x)
    for y in points:
        s.add(w[y] >= 0, w[31]-w[31-y] <= 11)
        if y > 1:
            s.add(w[y] <= w[y//2])
        for z in points:
            if z >= y:
                continue
            for m in range(32):
                if not m & (y | z):
                    s.add(w[m+y]+w[m+z] <= w[m]+w[m+y+z])
    if case == "moderate":
        s.add(w[1] <= 11-a)
    elif case == "large":
        s.add(w[1] >= 11-a)
    else:
        assert case == "small"
        s.add(w[1] <= Q(201, 100)*x)

    # A counterexample has at least one strict violation for every order.
    for p in permutations(points):
        violations = []
        for j, y in enumerate(p):
            for i in range(j+1):
                prefix = sum(p[:i])
                violations.append(w[prefix+y]-w[prefix]+sum(rates[i:j+1]) > 11)
        s.add(smt.Or(*violations))
    result = s.check()
    print(smt.__name__, case, result, flush=True)
    if result != smt.unsat:
        raise RuntimeError("the nonexistence of a counterexample was not verified")


if __name__ == "__main__":
    if sys.argv[1:] == ["z3"]:
        import z3 as backend
    elif sys.argv[1:] == ["cvc5"]:
        import cvc5.pythonic as backend
    else:
        raise SystemExit("Specify z3 or cvc5")
    for name in ("moderate", "large", "small"):
        verify(backend, name)
