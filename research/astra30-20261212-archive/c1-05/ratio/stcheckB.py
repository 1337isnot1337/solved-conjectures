"""Rational certificates for the star cases in FOUR-STAR.md.

Use highspy to suggest nonnegative multipliers. Only integer inequalities
on the input coefficients and rounded multipliers determine acceptance.
"""
from itertools import combinations, combinations_with_replacement, product

import highspy
import numpy as np

# Each line gives h_min, h_max, P_min, P_max in thousandths, followed
# by integer coefficients a, b, c, d, with theta = c+d. Only ratios matter.
BOXES = [
    (0, 650, 2108, 2600, 149026367, 44183869, 0, 674238156),
    (0, 500, 2600, 4000, 337251884, 87225068, 0, 313847842),
    (500, 650, 2600, 4000, 108765502, 21102368, 0, 806825026),
    (650, 950, 2108, 2700, 75228007, 22908623, 311065664, 522071838),
]

SINGLES = [1, 2, 4, 8]
FULL = 15
STAR = SINGLES + [FULL]
PAIRS = [
    (1, 15, 50000), (1, 3, 51627), (1, 7, (51350, 53100)),
    (3, 5, 50000), (3, 13, (52014, 49317)), (3, 7, 64000),
    (7, 11, 64000), (3, 15, 51627), (7, 15, 77000),
]
GRAM = 10**8
UNIT = GRAM * 10000
ROUND = 10**12


def require(cond):
    if not cond:
        raise ValueError("failed star certificate")


def coverage():
    bounds = [(0, 10000), (2108, 4000)]
    intervals = []
    for k, (lo, hi) in zip((0, 2), bounds):
        points = sorted({lo, hi} | {d for row in BOXES for d in row[k:k+2]}
                        | ({900, 1100} if k == 0 else {3920}))
        intervals.append(list(zip(points, points[1:])))
    for (l, h), (p, q) in product(*intervals):
        if l >= 900 and h <= 1100 and p >= 3920:
            continue
        if 2000 + 2*h <= p or 4000 + 12*h <= 3*p:
            continue
        require(any(a <= l and h <= b and c <= p and q <= d
                    for a, b, c, d, *_ in BOXES))


def chords():
    # (alpha, beta) with a common denominator, using consecutive
    # values of sqrt(r_i/r_j) in hundredths, then interchanging i,j.
    knots = [0, 43, 58, 71, 80, 89, 95, 98, 100]
    for u, v in zip(knots, knots[1:]):
        d = 100*(u + v)
        x, y = d + 20000, d + 2*u*v
        yield x, y, 2*d
        yield y, x, 2*d


class System:
    def __init__(self, i, j, g):
        types = sorted(set(STAR + [i, j]) - {0})
        self.edges = [(k, l) for k, l in combinations_with_replacement(types, 2)
                      if k & l]
        self.i, self.j, self.g = i, j, g
        self.n = len(self.edges) + 1  # final variable is w
        self.rows = []
        self.bounds = []
        self.solver = highspy.Highs()
        for name, value in [('output_flag', False), ('threads', 1),
                            ('presolve', 'off'), ('solver', 'simplex')]:
            self.solver.setOptionValue(name, value)
        inf = highspy.kHighsInf
        self.solver.addVars(self.n, np.full(self.n, -inf), np.full(self.n, inf))
        for k in types:
            self.add([(k, k)], 0)
        for m in range(2, 6):
            for occ in combinations_with_replacement(types, m):
                if occ[0] == occ[-1] or (m == 5 and not set(occ) <= set(STAR)):
                    continue
                pairs = list(combinations(occ, 2))
                if all(r & s for r, s in pairs):
                    self.add(pairs, UNIT)
        arms = [(k, FULL) for k in SINGLES]
        for edge in arms:
            self.add([edge], -527*(UNIT//1000), -UNIT)
        if j:
            self.add([(i, j)], 0, -UNIT)
            self.add([(i, j)], 0, (g - GRAM)*10000, UNIT)
            self.add([(i, j)], g*5858, (2*g - GRAM)*10000, UNIT)
        self.add([(FULL, FULL)], 0)
        self.add([(FULL, FULL)], 0, -UNIT)
        self.add(arms, 0, -UNIT)
        self.add(arms, 0)

    def add(self, pairs, rhs, scale=UNIT, aux=0):
        row = [0]*self.n
        for edge in pairs:
            row[self.edges.index(edge)] += scale
        row[-1] = aux
        nz = [(s, v) for s, v in enumerate(row) if v]
        self.solver.addRow(-highspy.kHighsInf, rhs/UNIT, len(nz),
                           [s for s, _ in nz], [v/UNIT for _, v in nz])
        self.rows.append(nz)
        self.bounds.append(rhs)

    def prove(self, obj, bound):
        # For every z in [-10,10]^n with A z <= b, check obj.z <= bound.
        # The scale below makes the objective convenient for the LP oracle.
        scale = max(max(map(abs, obj)), abs(bound), 1)
        s = self.solver
        s.changeColsCost(self.n, np.arange(self.n), [-x/scale for x in obj])
        for attempt in range(2):
            if attempt:
                s.clearSolver()
            s.run()
            residual = [x*UNIT*ROUND for x in obj]
            upper = 0
            for y, row, rhs in zip(s.getSolution().row_dual, self.rows,
                                   self.bounds, strict=True):
                weight = max(0, round(-y*ROUND))*scale
                if weight:
                    upper += weight*rhs
                    for k, v in row:
                        residual[k] -= weight*v
            if upper + 10*sum(map(abs, residual)) <= bound*UNIT*ROUND:
                return
        raise ArithmeticError((self.i, self.j, self.bounds[-4:], obj, bound))

    def check_box(self, box):
        lo, hi, p, q, a, b, c, d = box
        theta = c+d
        require(min(a, b, c, d) >= 0 and a + b + theta > 0)
        for k, rhs in enumerate((-lo, hi, -p, q), len(self.bounds) - 4):
            self.bounds[k] = rhs*(UNIT//1000)
            self.solver.changeRowBounds(k, -highspy.kHighsInf, rhs/1000)
        if self.j and not theta:
            return 0
        count = 0
        for x, y, d in (chords() if self.j else [(1, 0, 1)]):
            obj = [0]*self.n
            for vertex, factor in [(self.i, x), (self.j, y)]:
                for k in STAR:
                    if vertex & k:
                        pos = self.edges.index(tuple(sorted((vertex, k))))
                        obj[pos] += 7*factor*(a if k == FULL else b)
            bound = (x + y)*(a + 4*b + theta)
            if self.j:
                if (self.i, self.j) != (1, 15):
                    self.prove([v*(2*GRAM) for v in obj],
                               bound*(2*GRAM) - 7*d*theta*(GRAM - self.g))
                    count += 1
                obj[-1] = 7*d*theta
            self.prove(obj, bound)
            count += 1
        return count


def main():
    coverage()
    total = 0
    for i, j, g in PAIRS + [(i, 0, 0) for i in (1, 3, 7, 15)]:
        systems = {}
        for box in BOXES:
            c, d = box[-2:]
            if isinstance(g, tuple) and c+d:
                weight = (g[0]*c + g[1]*d)*1000 // (c+d)
            else:
                weight = 0 if isinstance(g, tuple) else g*1000
            if weight not in systems:
                systems[weight] = System(i, j, weight)
            total += systems[weight].check_box(box)
    print(f"{len(BOXES)} boxes, {total} integer upper bounds checked")


if __name__ == "__main__":
    main()
