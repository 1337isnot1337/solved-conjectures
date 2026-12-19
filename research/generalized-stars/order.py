"""Small-uniformity order test for generalized stars. See small.md."""

from itertools import combinations, permutations, product
import sys


def intervals(r, active, p):
    # For each possible last position of a special coordinate, pick a rank.
    rows = []
    for j in range(p, r+1):
        options = []
        for k in range(p):
            start = 1 if k == 0 else j-p+k
            A = tuple(i for i in active if start <= i < j)
            if A:
                options.append((k, A))
        rows.append(options)
    yield from product(*rows)


def check(engine, r, active):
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
    pts = tuple(1 << i for i in range(r))
    V = sum(pts)
    w = [smt.Real(f"w{i}") for i in range(V+1)]
    H = smt.Real("H")
    b = [smt.Real(f"b{i}") if i in active else 0 for i in range(r)]
    solver.add(r*H >= 1, sum(b) <= H, w[0] == 0, w[V] <= 1)
    for i in active:
        solver.add(b[i] >= 0)

    def inc(x, A):
        return w[A+x]-w[A]

    for i, x in enumerate(pts):
        solver.add(w[x] >= 0, inc(x, V-x) <= H)
        for y in pts[:i]:
            for A in range(V+1):
                if not A & (x | y):
                    if engine == "z3":
                        solver.add(inc(x, A) <= inc(x, A+y))
                    else:
                        solver.add(w[A+x]+w[A+y] <= w[A]+w[A+x+y])
        # Label by largest increment over the points already labelled.
        A = sum(pts[:i])
        for y in pts[i+1:]:
            solver.add(w[A+x] >= w[A+y])
            solver.add(smt.Implies(w[A+x] == w[A+y], w[V-x] <= w[V-y]))

    def maximum(items):
        top = items[0]
        for item in items[1:]:
            top = smt.If(top < item, item, top)
        return top

    # Include the two elementary special cases separately, for propagation.
    for i in active:
        solver.add((i+1)*(H-sum(b[:i+1])) >= 1)
        solver.add((r-i)*(H-sum(b[i:])) >= 1)
    blocks = 0
    for p in range(2, r+1):
        for choices in intervals(r, active, p):
            charges = []
            for u in range(p):
                costs = [H-sum(b[i] for i in A) for k, A in choices if k <= u]
                charges.append(maximum(costs) if costs else 0)
            solver.add(sum(charges) >= 1)
            blocks += 1

    # Positions in a run with no intervening branch are interchangeable.
    count = 0
    for order in permutations(pts):
        if any(order[i-1] > order[i] for i in range(1, r) if i not in active):
            continue
        bad = []
        for i in active:
            prefix = sum(order[:i])
            for j in range(i, r):
                if engine == "z3":
                    bad.append(inc(order[j], prefix) > H-sum(b[i:j+1]))
                else:
                    bad.append(w[prefix | order[j]]+sum(b[i:j+1]) > H+w[prefix])
        solver.add(smt.Or(*bad))
        count += 1
    answer = solver.check()
    print(engine, r, "".join(map(str, active)), blocks, count, answer, flush=True)
    if answer != smt.unsat:
        raise RuntimeError("Could not rule out a counterexample")
    return blocks, count


if __name__ == "__main__":
    for r in (4, 5):
        totals = [0, 0]
        for n in range(1, r):
            for active in combinations(range(1, r), n):
                a, b = check(sys.argv[1], r, active)
                totals[0] += a
                totals[1] += b
        print("Total", r, *totals, flush=True)
