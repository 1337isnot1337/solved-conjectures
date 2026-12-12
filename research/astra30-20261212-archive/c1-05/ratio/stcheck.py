"""Rational certificates for the star cases in FOUR-STAR.md.

Use highspy to suggest nonnegative multipliers. Only integer inequalities
on the input coefficients and rounded multipliers determine acceptance.
"""
from itertools import combinations, combinations_with_replacement, product

import highspy
import numpy as np

# Each line gives h_min, h_max, P_min, P_max in thousandths, followed
# by integer coefficients a, b, theta (only their ratios matter).
BOXES = [
    (0, 400, 2108, 4000, 222270534, 63838352, 522376059),
    (400, 500, 2108, 2400, 101805423, 37011220, 750149698),
    (400, 500, 2400, 2600, 142870489, 47300192, 667928742),
    (400, 500, 2600, 4000, 271139324, 62474314, 478963419),
    (500, 580, 2108, 2550, 121323389, 43009382, 706639083),
    (500, 540, 2550, 2750, 270533383, 80483148, 407534024),
    (540, 580, 2550, 2650, 195561137, 66975681, 536536140),
    (540, 580, 2650, 2750, 290623357, 85357991, 367944677),
    (500, 580, 2750, 2906, 177515816, 39676167, 663779517),
    (500, 580, 2906, 4000, 120038095, 22318169, 790689230),
    (580, 650, 2108, 2400, 63202991, 22949816, 844997743),
    (580, 620, 2400, 2550, 97929541, 34145123, 765489966),
    (620, 650, 2400, 2550, 84182064, 30819852, 792538526),
    (580, 603, 2550, 2620, 119597533, 39842589, 721032109),
    (603, 620, 2550, 2580, 99530163, 34956988, 760641884),
    (603, 620, 2580, 2620, 115490007, 39217314, 727640736),
    (580, 620, 2620, 2700, 200627256, 64343077, 542000437),
    (620, 635, 2550, 2620, 84206134, 27895445, 804212085),
    (635, 650, 2550, 2620, 75246364, 24841670, 825386955),
    (620, 650, 2620, 2700, 111813427, 36313200, 742933773),
    (580, 620, 2700, 2820, 255784214, 71004396, 460198203),
    (620, 650, 2700, 2820, 263340819, 80809052, 413422972),
    (580, 620, 2820, 2880, 157227130, 37259472, 693734981),
    (580, 620, 2880, 2950, 121310416, 24284774, 781550488),
    (620, 650, 2820, 2950, 148526882, 35550157, 709272492),
    (580, 650, 2950, 4000, 108663542, 21191611, 806570013),
    (650, 680, 2108, 2550, 69436033, 25152887, 829952419),
    (680, 720, 2108, 2550, 57463000, 20689734, 859778064),
    (650, 680, 2550, 2600, 67885787, 23082846, 839782827),
    (650, 665, 2600, 2625, 71961496, 24088471, 831684618),
    (650, 665, 2625, 2650, 99694048, 35577265, 757996894),
    (665, 680, 2600, 2625, 67374950, 22934016, 840888987),
    (665, 680, 2625, 2650, 59885442, 18598232, 865721629),
    (650, 680, 2650, 2700, 82441386, 26431020, 811834535),
    (650, 680, 2700, 2750, 150987546, 51281944, 643884680),
    (680, 700, 2550, 2600, 66796846, 24045951, 837019351),
    (680, 690, 2600, 2650, 59941113, 19456796, 862231702),
]

SINGLES = [1, 2, 4, 8]
FULL = 15
STAR = SINGLES + [FULL]
PAIRS = [
    (1, 15, 50000), (1, 3, 51627), (1, 7, 51627),
    (3, 5, 50000), (3, 13, 51627), (3, 7, 70000),
    (7, 11, 64000), (3, 15, 51627), (7, 15, 77000),
]
UNIT = 10**9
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
            self.add([edge], -527*10**6, -UNIT)
        if j:
            self.add([(i, j)], 0, -UNIT)
            self.add([(i, j)], 0, (g - 100000)*10000, UNIT)
            self.add([(i, j)], g*5858, (2*g - 100000)*10000, UNIT)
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
        lo, hi, p, q, a, b, theta = box
        require(min(a, b, theta) >= 0 and a + b + theta > 0)
        for k, rhs in enumerate((-lo, hi, -p, q), len(self.bounds) - 4):
            self.bounds[k] = rhs*10**6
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
                    self.prove([v*200000 for v in obj],
                               bound*200000 - 7*d*theta*(100000 - self.g))
                    count += 1
                obj[-1] = 7*d*theta
            self.prove(obj, bound)
            count += 1
        return count


def main():
    coverage()
    total = 0
    for args in PAIRS + [(i, 0, 0) for i in (1, 3, 7, 15)]:
        system = System(*args)
        total += sum(system.check_box(box) for box in BOXES)
    print(f"{len(BOXES)} boxes, {total} integer upper bounds checked")


if __name__ == "__main__":
    main()
