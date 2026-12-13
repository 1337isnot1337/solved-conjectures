"""Two exact encodings of the six-position interval lemma."""

from itertools import combinations, permutations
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

    V = 63
    points = [1 << i for i in range(6)]
    w = [smt.Real(f"w{mask}") for mask in range(V+1)]
    s = smt.Real("s")
    solver.add(w[0] == 0, w[V] == 6, s >= 0, 5*s <= 4)

    for x in points:
        solver.add(w[x] >= 0)
        for y in points:
            if y >= x:
                continue
            for a in range(V+1):
                if not a & (x | y):
                    solver.add(w[a+x]+w[a+y] <= w[a]+w[a+x+y])

    # Greedily order by greatest increment, breaking ties by terminal increment.
    for i, x in enumerate(points):
        a = sum(points[:i])
        for y in points[i+1:]:
            solver.add(w[a+x] >= w[a+y],
                       smt.Implies(w[a+x] == w[a+y], w[V-x] <= w[V-y]))

    count = 0
    if engine == "z3":
        # Use the explicit inequalities for z, the starting triple, w and the pair.
        for z in points:
            for b, c in combinations([x for x in points if x != z], 2):
                Z = z+b+c
                for t in points:
                    if t & Z:
                        continue
                    F = Z+t
                    bad = [w[z+b]-w[z] > 3, w[z+c]-w[z] > 3,
                           w[z+t]-w[z] > 2, w[F]-w[Z] > 2+s]
                    for y in points:
                        if not y & F:
                            bad.extend([w[z+y]-w[z] > 2-s,
                                        w[Z+y]-w[Z] > 2, w[F+y]-w[F] > 3])
                    solver.add(smt.Or(*bad))
                    count += 1
    else:
        # Independently sum the rates for every interval starting at a branch.
        rates = (0, s, 0, 1, s, 0)
        for p in permutations(points):
            if p[1] > p[2] or p[4] > p[5]:
                continue
            bad = []
            for i in (1, 3, 4):
                a = sum(p[:i])
                for j in range(i, 6):
                    bad.append(w[a+p[j]]-w[a]+sum(rates[i:j+1]) > 3+s)
            solver.add(smt.Or(*bad))
            count += 1
    if count != 180:
        raise RuntimeError(count)
    answer = solver.check()
    print(engine, count, answer, flush=True)
    if answer != smt.unsat:
        raise RuntimeError("Could not exclude a failed order")


if __name__ == "__main__":
    check(sys.argv[1])
