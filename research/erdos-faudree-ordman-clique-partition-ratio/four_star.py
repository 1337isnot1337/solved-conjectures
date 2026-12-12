"""Rational certificates for the star cases in FOUR-STAR.md.

Use highspy to suggest nonnegative multipliers. Only integer inequalities
on the input coefficients and rounded multipliers determine acceptance.
"""
from fractions import Fraction as F
from math import comb
from itertools import combinations, combinations_with_replacement, product

import highspy
import numpy as np

# Each line gives h_min, h_max, P_min, P_max in thousandths, followed
# by integer coefficients a, b, c, d, with theta = c+d. Only ratios matter.
BOXES = [
    (0, 700, 2108, 2550, 129979136, 40260301, 0, 708979659),
    (0, 500, 2550, 3750, 355870417, 91978925, 0, 276213883),
    (500, 600, 2550, 3750, 116840506, 22797556, 0, 791969269),
    (600, 700, 2550, 2850, 83740722, 16477356, 0, 850349853),
    (600, 700, 2850, 3750, 121831434, 22256347, 0, 789143177),
    (700, 900, 2108, 2700, 85756475, 28499888, 133542211, 666701762),
    (700, 800, 2700, 3050, 84719829, 17328099, 0, 845967775),
    (700, 800, 3050, 3750, 104532906, 17845866, 0, 824083632),
    (800, 900, 2700, 3100, 65687641, 18059433, 0, 862074626),
    (800, 900, 3100, 3750, 91479618, 15804345, 0, 845303000),
    (900, 1100, 2108, 2850, 40756124, 14136596, 575213296, 327484196),
    (900, 1100, 2850, 3750, 79864206, 19022057, 0, 844047566),
    (1100, 1350, 2108, 3050, 26363792, 9259594, 747074872, 189522961),
    (1350, 1600, 2108, 3050, 19823732, 8671528, 792146584, 153343573),
    (1100, 1600, 3050, 4000, 81086556, 24880825, 0, 819390145),
    (1600, 10000, 2108, 4000, 23021242, 8852090, 786616495, 154953905),
]

FULL = 15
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


def large_sum():
    # Check the two endpoints for capping a leaf penalty at 2.
    for p in [F(3, 4), F(1)]:
        for i in range(1, 12):
            for j in range(1, 13-i):
                require(i*j*p - (2*p-1)*comb(i, 2) - 2*comb(j, 2) <= 1)
    count = 0
    for i in range(10, 22):
        lo, hi = F(i, 20), F(i+1, 20)
        a = min(1, (1+lo)/2)
        m = (1 + (F(3, 4) + 3*a)/2)/9
        for j in range(30, 40):
            g, upper = F(j, 40), F(j+1, 40)
            if g > (1+hi)/2:
                continue
            r = [g] + [max(g, a + (F(3, 4)-upper)/k) for k in (1, 2, 3)]
            D = [4*p-1-hi for p in r]
            M = (1 + sum(p/d for p, d in zip(r, D)))/(7 + sum(1/d for d in D))
            require(0 < m <= M < g and 4*M <= 1+hi and min(D) > 0)
            intervals = [((p-M)/2, (p-m)/d) for p, d in zip(r, D)]
            for k in (2, 3):
                points = {F(-10), F(1)}
                for p in r[:k]:
                    points.update([-p, hi/2-p, hi-p, 1-p, (1+hi)/2-p])
                for y in points:
                    value = y
                    for p, (low, high) in zip(r[:k], intervals[:k]):
                        f = min(1, 1-p-y, 1-2*p+hi-2*y)
                        value += max(low*f, high*f)
                    require(value <= m)
            count += 1
    return count


def gram():
    r = F(51627, 100000)
    for numer, cross in [(51350, 52014), (53100, 49317)]:
        s = F(numer, 100000)
        prod = (1-2*r*r)*(1-3*s*s)/6
        require(2*r*r < 1 and 3*s*s < 1 and 3*s/2 >= F(77, 100))
        require((F(cross, 100000) - r*s)**2 <= 4*prod)
        require((F(64, 100) - 2*r*s)**2 <= prod)


def coverage():
    bounds = [(0, 10000), (2108, 4000)]
    intervals = []
    for k, (lo, hi) in zip((0, 2), bounds):
        points = sorted({lo, hi} | {d for row in BOXES for d in row[k:k+2]}
                        | ({1100} if k == 0 else {3750}))
        intervals.append(list(zip(points, points[1:])))
    for (l, h), (p, q) in product(*intervals):
        if h <= 1100 and (p >= 3750 or 2*p >= 4500 + 3*h):
            continue
        if 2000 + 2*h < p or 4000 + 12*h < 3*p:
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
    def __init__(self, i, j, g, limited, *, full=FULL, floor=527, target=F(1, 7)):
        self.full = full
        self.q = full.bit_length()
        self.star = [1 << k for k in range(self.q)] + [full]
        self.target = target
        types = sorted(set(self.star + [i, j]) - {0})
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
                if occ[0] == occ[-1] or (m == 5 and not set(occ) <= set(self.star)):
                    continue
                pairs = list(combinations(occ, 2))
                if all(r & s for r, s in pairs):
                    self.add(pairs, UNIT)
        arms = [(k, full) for k in self.star[:-1]]
        for edge in arms:
            self.add([edge], -floor*(UNIT//1000), -UNIT)
        if j:
            self.add([(i, j)], 0, -UNIT)
            self.add([(i, j)], 0, (g - GRAM)*10000, UNIT)
            self.add([(i, j)], g*5858, (2*g - GRAM)*10000, UNIT)
        if limited:
            self.add(arms*2 + [(full, full)]*3, 9*UNIT//2)
        self.add([(full, full)], 0)
        self.add([(full, full)], 0, -UNIT)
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
        num, den = self.target.numerator, self.target.denominator
        count = 0
        for x, y, d in (chords() if self.j else [(1, 0, 1)]):
            obj = [0]*self.n
            for vertex, factor in [(self.i, x), (self.j, y)]:
                for k in self.star:
                    if vertex & k:
                        pos = self.edges.index(tuple(sorted((vertex, k))))
                        obj[pos] += den*factor*(a if k == self.full else b)
            bound = num*(x + y)*(a + self.q*b + theta)
            if self.j:
                if (self.i, self.j) != (1, self.full):
                    self.prove([v*(2*GRAM) for v in obj],
                               bound*(2*GRAM) - den*d*theta*(GRAM - self.g))
                    count += 1
                obj[-1] = den*d*theta
            self.prove(obj, bound)
            count += 1
        return count


def main():
    coverage()
    gram()
    zones = large_sum()
    total = 0
    for i, j, g in PAIRS + [(i, 0, 0) for i in (1, 3, 7, 15)]:
        systems = {}
        for box in BOXES:
            c, d = box[-2:]
            if isinstance(g, tuple) and c+d:
                weight = (g[0]*c + g[1]*d)*1000 // (c+d)
            else:
                weight = 0 if isinstance(g, tuple) else g*1000
            limited = box[1] <= 1100
            key = weight, limited
            if key not in systems:
                systems[key] = System(i, j, weight, limited)
            total += systems[key].check_box(box)
    print(f"{zones} large-sum regions, {len(BOXES)} boxes, {total} integer upper bounds checked")


if __name__ == "__main__":
    main()
