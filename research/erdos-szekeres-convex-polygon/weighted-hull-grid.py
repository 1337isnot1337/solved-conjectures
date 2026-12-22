"""Finite step for weighted-hull-grid.md, using only Python 3.10+.

Rows 0, 1 and 2 are the first, second and third points. Row 3 names
the final three points of the cup through the rightmost third point.
Each chain length counts vertices.
"""
from itertools import combinations, permutations, product


class Test:
    def __init__(self, width):
        self.width = width
        self.points = list(product(range(3), range(width))) + [(3, j) for j in range(3)]
        self.names = {("true",): 1}
        self.clauses = [(1,)]
        self.x = self.order(False)
        self.y = self.order(True)
        self.turn = {}
        for i, j, k in combinations(self.points, 3):
            t = self.var("turn", i, j, k)
            for a, b, c in ((i, j, k), (j, k, i), (k, i, j)):
                self.turn[a, b, c] = t
                self.turn[c, b, a] = -t
        end = [(2, width-1), (3, 0), (3, 1), (3, 2)]
        for p in combinations(end, 3):
            self.forbid(-self.turn[p])
        self.rules("x", self.x, self.y, self.turn)
        self.rules("y", self.y, self.x, {p: -t for p, t in self.turn.items()})

    def var(self, *name):
        return self.names.setdefault(name, len(self.names)+1)

    def forbid(self, *condition):
        # The literal 1 is true. At least one argument must be false.
        if -1 not in condition:
            self.clauses.append(tuple(-v for v in condition if v != 1))

    def order(self, swap):
        """Literal for i preceding j in the chosen coordinate."""
        before = {}
        for i, j in combinations(self.points, 2):
            r, a = i
            s, b = j
            known = None
            if s == 3:
                if not swap:
                    known = 1
            else:
                if swap:
                    r, s = 2-r, 2-s
                if r <= s and a <= b:
                    known = 1
                elif r >= s and a >= b:
                    known = -1
            if known is None:
                known = self.var("order", swap, i, j)
            before[i, j] = known
            before[j, i] = -known
        return before

    def rules(self, axis, x, y, turn):
        # Try every tuple compatible with the fixed comparisons.
        def possible(n):
            for p in permutations(self.points, n):
                if all(x[e] != -1 for e in combinations(p, 2)):
                    yield p

        def pairs(name):
            return {e: self.var(axis, name, *e) for e in possible(2)}

        # Last two points of a cap, and endpoint pairs of caps and cups.
        last3, last4 = pairs("last3"), pairs("last4")
        cap3, cap4 = pairs("cap3"), pairs("cap4")
        cup4, cup5 = pairs("cup4"), pairs("cup5")
        for i, j, k in possible(3):
            order = x[i, j], x[j, k]
            t = turn[i, j, k]
            self.forbid(*order, y[i, j], y[k, j], t)
            self.forbid(*order, -t, -cap3[i, k])
            self.forbid(*order, -t, -last3[j, k])
            self.forbid(*order, -t, last3[i, j], -last4[j, k])
            self.forbid(*order, -t, last4[i, j])

            # Prepend i to a cup from j to k when ij falls.
            self.forbid(*order, y[j, i], cup4[j, k], -cup5[i, k])
            self.forbid(*order, y[j, i], cup5[j, k], cap3[i, k])

        for i, j, k, l in possible(4):
            order = x[i, j], x[j, k], x[k, l]
            a, b = turn[i, j, k], turn[j, k, l]
            self.forbid(*order, a, b, -cup4[i, l])
            self.forbid(*order, -a, -b, -cap4[i, l])

        for e in possible(2):
            self.forbid(cap4[e], cup5[e])


def dimacs(test, path):
    with open(path, "w") as out:
        print("p cnf", len(test.names), len(test.clauses), file=out)
        for clause in test.clauses:
            print(*clause, 0, file=out)


def propagation(clauses):
    """Return the closure under unit clauses, or None on a contradiction."""
    from collections import defaultdict
    uses = defaultdict(list)
    initial = []
    for clause in clauses:
        for v in clause:
            uses[v].append(clause)
        if len(clause) == 1:
            initial.append(clause[0])

    def close(choices):
        fixed = set()
        queue = initial + list(choices)
        while queue:
            h = queue.pop()
            if h in fixed:
                continue
            if -h in fixed:
                return None
            fixed.add(h)
            for clause in uses[-h]:
                left = [v for v in clause if -v not in fixed]
                if not left:
                    return None
                if len(left) == 1:
                    queue.append(left[0])
        return fixed
    return close


def proof(g):
    """Split on six named comparisons or chain flags whenever still undecided."""
    close = propagation(g.clauses)
    a, b, c = [[(r, i) for i in range(5)] for r in range(3)]
    end = (3, 2)
    cases = (
        g.names["x", "last4", c[3], c[4]],
        g.turn[b[2], c[2], c[3]],
        g.names["x", "last3", c[2], c[3]],
        g.y[a[3], b[4]],
        g.turn[b[0], c[0], c[2]],
        g.names["x", "cap3", a[2], end],
    )

    def check(choices):
        fixed = close(choices)
        if fixed is None:
            return 1
        for v in cases:
            if v not in fixed and -v not in fixed:
                return check(choices + [v]) + check(choices + [-v])
        raise ValueError(f"unresolved case {choices}")

    return check([])


if __name__ == "__main__":
    import sys
    t = Test(5)
    print(len(t.names), "variables", len(t.clauses), "clauses")
    print(proof(t), "contradictions")
    if len(sys.argv) == 2:
        dimacs(t, sys.argv[1])
