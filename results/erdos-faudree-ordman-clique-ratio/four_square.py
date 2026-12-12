"""Integer simplex certificates for the outside rows in FOUR-SQUARE.md.

HiGHS suggests multipliers and a subdivision. Every accepted simplex
uses a single set of stationary multipliers at all four vertices.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb

import highspy
import numpy as np

S = range(4)
EDGES = list(product((0, 1), (2, 3)))
SCALE = 10**11


class Check:
    def __init__(self, kind, high, beta, active_edge):
        # Vertices 0,1 are opposite, as are 2,3. Each L sees edge 02.
        # Each T sees the entire square. Two outside types intersect.
        self.beta = beta  # in twentieths
        outside = range(4, 4+len(kind))
        pairs = [(i, i) for i in S] + EDGES
        for z, letter in zip(outside, kind):
            pairs.extend((i, z) for i in (S if letter == 'T' else [0, 2]))
        if len(kind) == 2:
            pairs.append((4, 5))
        n = self.n = len(pairs)+1
        unit = np.eye(n, dtype=np.int64)
        one = unit[0]

        def y(i, j):
            pair = min(i, j), max(i, j)
            if pair not in pairs:
                return one*0
            return unit[pairs.index(pair)+1]

        # Rows are the coefficients of inequalities L X >= 0, scaled
        # by 1000. The constant is the first coordinate of X.
        rows = [1000*one]
        for i in S:
            rows.append(1000*(2*one+y(i, i)))
        for i, j in EDGES:
            rows.append(1000*y(i, j)-527*one)
            for a, b in [(1, 1), (1, 2), (1, 3), (2, 1), (3, 1),
                         (2, 2), (2, 3), (3, 2), (3, 3), (4, 4)]:
                rows.append(1000*(one-comb(a, 2)*y(i, i)-comb(b, 2)*y(j, j)
                                  - a*b*y(i, j)))
        for i, j in pairs[8:]:
            rows.extend([1000*(one-y(i, j)), 1000*(10*one+y(i, j))])
        for z in outside:
            for i, j in EDGES:
                if (i, z) not in pairs or (j, z) not in pairs:
                    continue
                for a, b in [(1, 1), (1, 2), (2, 1), (2, 2), (3, 1), (1, 3)]:
                    rows.append(1000*(one-comb(a, 2)*y(i, i)-comb(b, 2)*y(j, j)
                                      - a*b*y(i, j)-a*y(i, z)-b*y(j, z)))
        if len(kind) == 2:
            rows.append(1000*y(4, 5)-high*one)
            for i in S:
                if (i, 4) in pairs:
                    rows.append(1000*(one-y(i, 4)-y(i, 5)-y(4, 5)))
            for i, j in EDGES:
                if (i, 4) in pairs and (j, 4) in pairs:
                    rows.append(1000*(one-y(i, j)-y(4, 5)-y(i, 4)
                                      - y(j, 4)-y(i, 5)-y(j, 5)))
        if active_edge is not None:
            rows.append(1000*sum(y(i, j) for i in active_edge for j in S)
                        - 930*one)

        self.local = [[(k, int(row[k])) for k in np.flatnonzero(row)]
                      for row in rows]
        self.R = np.array([[7*y(i, j)-one for j in S]
                           for i in range(4+len(kind))])

        # Search in four copies of the local system, with one shared
        # set of stationary equations. An extra slack is penalized just
        # for the numerical search. It is absent from the integer proof.
        inf = highspy.kHighsInf
        h = self.solver = highspy.Highs()
        h.setOptionValue("output_flag", False)
        h.setOptionValue("threads", 1)
        h.setOptionValue("presolve", "off")
        h.setOptionValue("solver", "simplex")
        h.addVars(4*n+1, [-inf]*(4*n)+[0.], [inf]*(4*n+1))
        h.changeColCost(4*n, 20.)
        for corner in S:
            for row in self.local:
                h.addRow(-inf, 0., len(row), [k+corner*n for k, _ in row],
                         [-a/1000 for _, a in row])
        h.addRow(1., 1., 4, [k*n for k in S], [1.]*4)
        self.start = h.getNumRow()
        for _ in range(7):
            h.addRow(-inf, 0., 1, [4*n], [-1.])
        self.old = np.full((7, 4*n), np.nan)

    def prove(self, V, D):
        # Vertices are the integer rows of V divided by D.
        # Each row R_i is scaled by 7D and the objective by 140D.
        R = V @ self.R
        G = R[:3] - R[3]
        C = np.concatenate([G, -G, R[3:4]])
        F = 20*R[4:].sum(axis=0) + self.beta*R[3]
        h = self.solver
        mat = C.reshape(7, -1)/(7*D)
        for i, j in zip(*np.where(mat != self.old)):
            h.changeCoeff(self.start+i, j, mat[i, j])
        self.old = mat
        h.changeColsCost(4*self.n, np.arange(4*self.n), -F.ravel()/(140*D))
        h.run()
        solution = h.getSolution()
        dual = [max(0, round(-a*SCALE)) for a in solution.row_dual]

        # All calculations from here through the acceptance test use
        # integers. Multipliers have denominator SCALE.
        if len(dual) != self.start+7:
            raise ValueError("missing multipliers")
        m = len(self.local)
        for corner in S:
            residual = [1000*SCALE*x for x in F[corner].tolist()]
            for mult, row in zip(dual[self.start:], C[:, corner].tolist()):
                for j, x in enumerate(row):
                    residual[j] -= 20000*mult*x
            for mult, row in zip(dual[corner*m:(corner+1)*m], self.local):
                if mult:
                    for j, x in row:
                        residual[j] += 140*D*mult*x
            if residual[0] + 10*sum(map(abs, residual[1:])) > 0:
                return solution.col_value[:-1:self.n]
        return None

    def visit(self, V, D=1):
        if D > 2**24:
            raise ArithmeticError("subdivision failed")
        weights = self.prove(V, D)
        if weights is None:
            return 1

        def priority(pair):
            i, j = pair
            return ((weights[i]+0.06)*(weights[j]+0.06)
                    * sum((V[i]-V[j])**2))

        i, j = max(combinations(S, 2), key=priority)
        total = 0
        for k in (i, j):
            W = 2*V
            W[k] = V[i]+V[j]
            total += self.visit(W, 2*D)
        return total


def check_scalars():
    def lower(a, b, bound):
        # H(a,b) = (a+b)/2 + sqrt(ab).
        if min(a, b) < 0 or max(0, bound - (a+b)/2)**2 > a*b:
            raise ArithmeticError("scalar bound failed")

    t = F(1, 7)
    m = t - (1-4*t)/20
    for upper, reward in [(1473, 2500), (973, 2715), (930, 2929)]:
        lower(m, 2*t+(8*t-F(upper, 1000))/20-m, F(reward, 10000))
    eps = F(22, 1000)
    s, l, u = t+eps, t-9*eps/10, t-2*eps/5
    lower(s, u, F(2929, 10000))
    lower(s, l, (1-F(51627, 100000))*F(5858, 10000))
    lower(l, u, F(255, 1000))
    lower(l, 2*t-l, F(28, 100))
    lower(l, 2*t+9*eps/20-l, F(2929, 10000))


def main():
    check_scalars()
    leaves = systems = 0
    for kind, high, beta in [('L', 0, 18), ('T', 0, 8), ('TT', 510, -9),
                             ('LT', 510, 0), ('LT', 560, -9)]:
        edges = {'T': [(0, 2)], 'TT': [None]}.get(kind, [(0, 2), (0, 3), (1, 3)])
        for edge in edges:
            check = Check(kind, high, beta, edge)
            leaves += check.visit(np.eye(4, dtype=np.int64))
            systems += 1
    print(f"{systems} outside-row systems, {leaves} simplices certified")


if __name__ == "__main__":
    main()
