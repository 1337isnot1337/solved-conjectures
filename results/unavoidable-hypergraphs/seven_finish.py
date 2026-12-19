"""Last two phases of the seven-uniform estimate. See seven-finish.md."""

from itertools import combinations, permutations
import sys


def orders(pts, case):
    # Equal zeroes mark the removed positions. The second and third positions
    # are interchangeable, as are the last two.
    prefix = {"singleton": (0,), "pair": (0, 0)}.get(case, ())
    free = pts + [0]*(7-len(pts)-len(prefix))
    seen = set()
    for tail in permutations(free):
        order = prefix + tail
        if order in seen:
            continue
        seen.add(order)
        if order[1] > order[2] or order[5] > order[6]:
            continue
        if case == "four" and order[:3].count(0) == 2 and order[3] != 0:
            continue
        yield order


def check(engine, case, n, expected):
    if engine == "z3":
        import z3 as smt
    elif engine == "cvc5":
        import cvc5.pythonic as smt
    else:
        raise SystemExit("Specify z3 or cvc5")

    pts = [1 << i for i in range(n)]
    V = sum(pts)
    s = smt.Real("s")
    w = [smt.Real(f"w{i}") for i in range(V+1)]
    solver = smt.SolverFor("QF_LRA")
    if engine == "cvc5":
        solver.set("produce-proofs", "true")
        solver.set("check-proofs", "true")

    def inc(x, A):
        return w[A+x]-w[A]

    solver.add(w[0] == 0, w[V] <= 60, s >= 3, s <= 5)
    for i, x in enumerate(pts):
        solver.add(w[x] >= 0)
        for y in pts[:i]:
            for A in range(V+1):
                if not A & (x | y):
                    if engine == "z3":
                        solver.add(inc(x, A+y) >= inc(x, A))
                    else:
                        solver.add(w[A+x]+w[A+y] <= w[A]+w[A+x+y])

    if case in ("singleton", "pair"):
        for x in pts:
            solver.add(w[x] <= 15-s)
        if case == "pair":
            solver.add(w[V] < 45+s)
        else:
            for triple in combinations(pts, 3):
                solver.add(w[sum(triple)] <= 40)
    elif case == "five":
        F, v = sum(pts[:4]), pts[4]
        solver.add(w[F] > 35, inc(v, F) > 15, inc(v, F) <= 20)
        for x, y in combinations(pts, 2):
            solver.add(w[x+y] <= 35)
    else:
        for x in pts:
            solver.add(smt.Or(inc(x, V-x) > 15+2*s,
                              smt.And(*[inc(x, y) > 15+s for y in pts if y != x])))

    movable = pts[:4] if case == "five" else pts
    for i, x in enumerate(movable):
        A = sum(movable[:i])
        for y in movable[i+1:]:
            solver.add(w[A+x] >= w[A+y])
            solver.add(smt.Implies(w[A+x] == w[A+y], w[V-x] <= w[V-y]))

    count = 0
    for order in orders(pts, case):
        bad = []
        if engine == "z3":
            z, b, d, t, u, a, c = order
            Z = z+b+d
            F = Z+t
            if case != "four":
                bad.extend([inc(b, z) > 30, inc(d, z) > 30])
            bad.extend([inc(t, z) > 15+s, inc(t, Z) > 15+2*s,
                        inc(u, z) > 15, inc(u, Z) > 15+s, inc(u, F) > 30])
            for y in (a, c):
                bad.extend([inc(y, z) > 15-s, inc(y, Z) > 15,
                            inc(y, F) > 30-s, inc(y, F+u) > 30])
        else:
            rates = (0, s, 0, 15-s, s, s, 0)
            for i in (1, 3, 4, 5):
                for j in range(i, 7):
                    if case == "four" and j < 3:
                        continue
                    cost = inc(order[j], sum(order[:i])) + sum(rates[i:j+1])
                    bad.append(cost > 30+s)
        solver.add(smt.Or(*bad))
        count += 1

    if count != expected:
        raise RuntimeError((case, count, expected))
    answer = solver.check()
    print(engine, case, count, answer, flush=True)
    if answer != smt.unsat:
        raise RuntimeError("Could not rule out a failed order")


if __name__ == "__main__":
    for case, n, count in (("four", 4, 198), ("five", 5, 690),
                           ("pair", 5, 60), ("singleton", 6, 180)):
        check(sys.argv[1], case, n, count)
