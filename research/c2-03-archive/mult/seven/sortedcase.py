"""Exact linear arithmetic for two seven-position lemmas. See seven.md."""

from itertools import combinations
import sys


def check(engine, lemma, case):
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

    pts = [1 << i for i in range(7)]
    V = sum(pts)
    w = [smt.Real(f"w{i}") for i in range(V+1)]

    def inc(x, S):
        return w[S+x]-w[S]

    solver.add(w[0] == 0, w[V] <= 126)
    for x in pts:
        solver.add(w[x] >= 0)
        for y in pts:
            if x >= y:
                continue
            for S in range(V+1):
                if not S & (x | y):
                    if engine == "z3":
                        solver.add(inc(x, S+y) >= inc(x, S))
                    else:
                        solver.add(w[S+x]+w[S+y] <= w[S]+w[S+x+y])

    # Interchangeable first pair.
    solver.add(w[1] >= w[2])
    if lemma == "initial":
        fixed = 3
        limit = 45
        solver.add(w[fixed] > 14)
    else:
        fixed = 7
        limit = 42
        solver.add(inc(4, 3) > 36, w[fixed] <= 42)
        for x in pts:
            solver.add(w[x] <= 18)

    rest = [x for x in pts if not x & fixed]
    for x in rest:
        solver.add(smt.Or(*[inc(y, fixed+x) > limit for y in rest if x != y]))
    a, b, c, d = rest[:4]
    solver.add(inc(b, fixed+a) > limit)
    if case == "path":
        solver.add(inc(c, fixed+b) > limit)
    else:
        solver.add(inc(a, fixed+b) > limit, inc(d, fixed+c) > limit)

    if lemma == "terminal" and case == "disjoint":
        # Without a directed path on three points, the arcs form a matching
        # of two-cycles. Orient each pair and then order the pairs.
        for x, partner in ((a,b), (b,a), (c,d), (d,c)):
            for y in rest:
                if y != x and y != partner:
                    solver.add(inc(y, fixed+x) <= limit)
        solver.add(inc(c, fixed+d) > limit)
        solver.add(w[a] >= w[b], w[c] >= w[d], w[a+b] >= w[c+d])

    count = 0
    if lemma == "initial":
        for Z in combinations(pts, 3):
            left = [x for x in pts if x not in Z]
            for X in combinations(left, 2):
                if engine == "z3":
                    bad = [inc(x, sum(Z)) > 45 for x in left]
                    for x in X:
                        bad.extend([inc(x, sum(Z)) > 39, inc(x, V-sum(X)) > 57])
                else:
                    B = [y for y in left if y not in X]
                    bad = [inc(y, sum(Z)) > 45 for y in B]
                    for x in X:
                        bad.extend([inc(x, sum(Z)) > 39, inc(x, sum(Z)+sum(B)) > 57])
                solver.add(smt.Or(*bad))
                count += 1
    else:
        for B in combinations(pts, 2):
            left = [x for x in pts if x not in B]
            if engine == "cvc5":
                # In a counterexample every D-admissible trial must leave just
                # one J-failure and a four-point obstruction after fixing it.
                opts = []
                for v in left:
                    F = sum(B)+v
                    opts.append(inc(v, sum(B)) > 57)
                    arcs = []
                    for x in left:
                        if x != v:
                            arcs.append(smt.Or(*[inc(y, F+x) > 42 for y in left
                                                 if y != v and y != x]))
                    opts.append(smt.And(inc(v, sum(B)) > 36, w[F] <= 42, *arcs,
                                        *[inc(x, sum(B)) <= 36 for x in left if x != v]))
                solver.add(smt.Or(*opts))
            for Y in combinations(left, 3):
                if engine == "z3":
                    bad = [inc(x, sum(B)) > 57 for x in left]
                    for y in Y:
                        bad.extend([inc(y, sum(B)) > 36, inc(y, V-sum(Y)) > 42])
                else:
                    X = [x for x in left if x not in Y]
                    bad = [inc(x, sum(B)) > 57 for x in X]
                    for y in Y:
                        bad.extend([inc(y, sum(B)) > 36, inc(y, sum(B)+sum(X)) > 42])
                solver.add(smt.Or(*bad))
                count += 1

    if count != 210:
        raise RuntimeError(count)
    answer = solver.check()
    print(engine, lemma, case, count, answer, flush=True)
    if answer != smt.unsat:
        raise RuntimeError("Could not exclude a failed order")


if __name__ == "__main__":
    for lemma in ("initial", "terminal"):
        for case in ("path", "disjoint"):
            check(sys.argv[1], lemma, case)
