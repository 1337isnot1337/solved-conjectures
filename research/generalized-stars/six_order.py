"""Exact product and coordinate-order checks for six.md.

Use --products-only for a standard-library check of the arithmetic.
The ordering check uses python-sat. Z3 and cvc5 are optional alternatives
to the integer comparisons.
For example, in a word 12-234-3 the first factor is d_1 d_2 and the
coefficient of the product of the three factors is n^3.
"""

import argparse
from itertools import combinations, combinations_with_replacement, permutations, product

from order import intervals


# These are proposed upper bounds, not trusted arithmetic premises.
# check_products verifies each one against the construction list.
EXTRA = {
    "1234": (
        "12-234-3 1234-1234-2-34 1234-2-234-234 1234-2-234-34 1234-2-34 2-234-34 "
        "234-3-3 234-3-4"
    ),
    "12345": (
        "1-1234-1234-345 1-1234-12345-345 1-1234-234-234 1-12345-234-234 "
        "12-12-12345-2345 12-12345-2345-4 12-234-3 123-12345-3-345 1234-2-2345-2345 "
        "1234-2-34 1234-3-4 12345-12345-2-3 12345-12345-2-345 12345-12345-23-3 "
        "12345-2-2-2345 12345-2-234-2345 12345-2-2345-2345 12345-2-2345-3 12345-2-34 "
        "12345-23-2345-345 12345-2345-345-45 2-234-34 2-2345-3 2-2345-34 2-2345-45 "
        "23-2345-4 234-3-3 234-3-4 234-3-45 234-345-4 2345-3-4"
    ),
    "1235": (
        "12-12-1235-235 12-1235-1235-3 123-1235-3-35 1235-1235-2-35 1235-2-23-235 "
        "1235-2-235-35 1235-23-235-35 1235-235-3-35 2-235-3"
    ),
    "124": (
        "124-2-24-24"
    ),
    "1245": (
        "1-1245-24-24 1-1245-24-245 1-1245-245-245 124-2-24-24 124-2-24-245 "
        "124-2-245-245 124-245-245-4 1245-2-2-245 1245-2-245-45 1245-245-245-4"
    ),
    "125": (
        "125-2-2-25"
    ),
    "1345": (
        "13-1345-3-345 13-1345-345-45"
    ),
    "135": (
        "13-135-3-35"
    ),
    "234": (
        "234-3-3 234-3-4"
    ),
    "2345": (
        "2-2345-3 2-2345-45 234-3-3 234-3-4 234-3-45 2345-3-4"
    ),
    "235": (
        "2-235-3"
    ),
}


def mask(indices):
    return sum(1 << i for i in indices)


def reduce_min(factors):
    """If a degree product divides another, keep just the smaller one."""
    return tuple(sorted(t for t in set(factors) if not any(
        s != t and s & t == s for s in factors)))


def constructions(active):
    """A word lists minima of degree products. Pad it on the left by n's."""
    words = set()
    for p in range(2, 7):
        for spec in intervals(6, active, p):
            bounds = [reduce_min([mask(J) for k, J in spec if k <= u]) for u in range(p)]
            words.add(tuple(q for q in bounds if q))
    if {2, 3} <= set(active):
        words.add(((mask([2]), mask([3])),) * 2)
    if 3 in active and min(active) < 3:
        words.add(((mask(i for i in active if i <= 3),), (mask([3]),), (mask([3]),)))
    if {2, 3, 4} <= set(active):
        u = [mask(i for i in active if i <= 3), mask([2, 3, 4])]
        words.add((reduce_min(u), reduce_min(u + [mask([3, 4])]), (mask([3]),)))

    # Only a subset of the constructions is needed for the upper-bound proof.
    def dominates(s, t):
        return len(s) <= len(t) and all(
            all(any(x & y == x for x in b) for y in a)
            for a, b in zip(reversed(s), reversed(t))
        )

    return [t for t in sorted(words) if not any(s != t and dominates(s, t) for s in words)]


def check_averages(active, words, extra):
    """Check domination using exponents in n / prod(d_i) and the d_i."""
    def powers(row):
        return (len(row), *(sum(not t & (1 << i) for t in row) for i in active))

    # For each construction, n^6 divided by its size term is the maximum
    # of the monomials with the following exponent vectors.
    terms = [{powers(row) for row in product(*word)} for word in words]
    fixed = [v for term in terms if len(term) == 1 for v in term]

    def covers(target, points):
        # Compare with an average of up to three vectors, clearing denominators.
        for k in (1, 2, 3):
            for rows in combinations_with_replacement(points, k):
                if all(sum(col) <= k * b for col, b in zip(zip(*rows), target)):
                    return True
        return False

    for w in extra:
        target = powers(w)
        if covers(target, fixed):
            continue
        # For one more construction, try every possible maximizing monomial.
        if not any(all(covers(target, fixed + [v]) for v in term)
                   for term in terms if len(term) > 1):
            raise RuntimeError(f"unproved integer comparison {active} {w}")


def check_products(active, words, engine):
    """Prove each proposed monomial at most the maximum construction size."""
    key = "".join(map(str, active))
    extra = [tuple(mask(map(int, t)) for t in w.split("-"))
             for w in EXTRA.get(key, "").split()]
    if not extra:
        return []
    if engine == "integer":
        check_averages(active, words, extra)
    else:
        check_losses(active, words, extra, engine)
    return [tuple((t,) for t in w) for w in extra]


def check_losses(active, words, extra, engine):
    """Alternative exact linear arithmetic verification."""
    if engine == "z3":
        import z3 as smt
    else:
        import cvc5.pythonic as smt
    solver = smt.SolverFor("QF_LRA")
    if engine == "cvc5":
        solver.set("produce-proofs", "true")
        solver.set("check-proofs", "true")
    h = smt.Real("H")
    rates = {i: smt.Real(f"b{i}") for i in active}
    solver.add(h >= sum(rates.values()), *(u >= 0 for u in rates.values()))

    def loss(t):
        return h - sum(v for i, v in rates.items() if (1 << i) & t)

    def charge(q):
        top = loss(q[0])
        for t in q[1:]:
            top = smt.If(top >= loss(t), top, loss(t))
        return top

    for w in words:
        solver.add(sum(charge(q) for q in w) >= 1)
    for w in extra:
        solver.push()
        solver.add(sum(loss(t) for t in w) < 1)
        if solver.check() != smt.unsat:
            raise RuntimeError(f"unproved arithmetic comparison {active} {w}")
        solver.pop()


def clauses(active, words, *, rank=6, greedy=False, record=None):
    """Return clauses satisfied by any obstructing relation exceeding the bound."""
    points = tuple(1 << i for i in range(rank))
    full = sum(points)
    a = min(active)
    A = mask(active)

    def interval(i, j):
        return A & ((1 << j) - (1 << i))

    products = sorted({interval(i, j) for i in active for j in range(i + 1, rank + 1)})
    positions = {} if record is None else record
    cnf = []

    def atom(*key):
        return positions.setdefault(key, len(positions) + 1)

    def test(S, x, t):
        return atom("support", S, x, t)

    def before(t, u):
        return atom("order", t, u) if t < u else -atom("order", u, t)

    def state(S, w):
        return atom("count", S, w)

    # Sort products by value, breaking equalities by mask. A common set of
    # factors can be cancelled on both sides, also for the tie break.
    for t, u in combinations(products, 2):
        if t & u == t:
            cnf.append([before(t, u)])
        elif t & u:
            t0, u0 = t & ~u, u & ~t
            cnf.append([-before(t, u), before(t0, u0)])
            cnf.append([before(t, u), -before(t0, u0)])
    for t, u, v in combinations(products, 3):
        cycle = [before(t, u), before(u, v), before(v, t)]
        cnf.extend([cycle, [-z for z in cycle]])

    # Obstruction supplies a test for each of these coordinate orders.
    orders = 0
    for p in permutations(points):
        if any(p[i-1] > p[i] for i in range(1, rank) if i not in active):
            continue
        cnf.append([test(sum(p[:i]), p[j-1], interval(i, j))
                    for i in active for j in range(i + 1, rank + 1)])
        orders += 1

    # A subword represents a multiset of factors already used for counting.
    subs = sorted({tuple(sorted(v)) for w in words
                   for k in range(len(w) + 1) for v in combinations(w, k)})
    cnf.append([state(0, ())])
    for w in words:
        cnf.append([-state(full, tuple(sorted(w)))])
    for S in range(full + 1):
        k = S.bit_count()
        for x in points:
            if S & x:
                continue
            if k >= a:
                for t in products:
                    c = test(S, x, t)
                    for y in points:
                        if not (S | x) & y:
                            cnf.append([-c, test(S | y, x, t)])
                    for u in products:
                        if t == u:
                            continue
                        if t & u == t:
                            cnf.append([-c, test(S, x, u)])
                        elif t & u != u:
                            cnf.append([-c, -before(t, u), test(S, x, u)])

            for w in subs:
                # Pay n for x, or use its conditional support at a smaller cost.
                if len(w) <= max(k - a, 0):
                    cnf.append([-state(S, w), state(S | x, w)])
                if not w or len(w) > k + 1 - a:
                    continue
                for q in sorted(set(w)):
                    v = list(w)
                    v.remove(q)
                    cnf.append([-state(S, tuple(v)), state(S | x, w)]
                               + [-test(S, x, t) for t in q])

    # Choose a first test of minimum support at level a, then always
    # append a coordinate minimizing the support given the current prefix.
    if greedy:
        for k in range(a, rank):
            S, x = (1 << k) - 1, 1 << k
            sets = (sum(z) for z in combinations(points, k)) if k == a else (S,)
            for T in sets:
                for y in points:
                    if not T & y and (T, y) != (S, x):
                        for t in products:
                            cnf.append([-test(T, y, t), test(S, x, t)])
        return cnf, orders

    # Choose labels maximizing this fixed prefix of the support bit vector.
    vector = [(S, x, t) for i in active for S in combinations(points, i)
              for t in dict.fromkeys(interval(i, j) for j in range(rank, i, -1))
              for x in points if x not in S][:64]
    for u, v in combinations(points, 2):
        def swap(x):
            return v if x == u else u if x == v else x

        guard = []
        for j, (S, x, t) in enumerate(vector):
            left = test(sum(S), x, t)
            right = test(sum(map(swap, S)), swap(x), t)
            if left == right:
                continue
            equal = atom("prefix", u, v, j)
            cnf.append(guard + [left, -right])
            cnf.append(guard + [equal, left])
            cnf.append(guard + [equal, -right])
            guard = [-equal]
    return cnf, orders


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sat", default="cadical195", choices=("cadical195", "glucose42"))
    parser.add_argument("--arithmetic", default="integer", choices=("integer", "z3", "cvc5"))
    parser.add_argument("--products-only", action="store_true",
                        help="check only the auxiliary product comparisons")
    args = parser.parse_args()
    if not args.products_only:
        from pysat.solvers import Solver
    totals = [0] * 4
    for bits in range(1, 32):
        active = tuple(i for i in range(1, 6) if bits & (1 << (i-1)))
        base = constructions(active)
        extra = check_products(active, base, args.arithmetic)
        if args.products_only:
            totals[1] += len(extra)
            continue
        cnf, orders = clauses(active, base + extra)
        with Solver(name=args.sat, bootstrap_with=cnf) as solver:
            if solver.solve() is not False:
                raise RuntimeError(f"ordering check failed for {active}")
        row = [len(base), len(extra), orders, len(cnf)]
        totals = [x + y for x, y in zip(totals, row)]
        print("".join(map(str, active)), *row, "UNSAT", flush=True)
    if args.products_only:
        print(f"Verified {totals[1]} auxiliary products with {args.arithmetic}")
    else:
        print("All 31 active sets:", *totals)


if __name__ == "__main__":
    main()
