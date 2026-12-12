"""Rational identities and exact matrix tests for STRIPS.md. Standard library."""

from fractions import Fraction as F
from math import comb, isqrt, lcm
from pathlib import Path
from runpy import run_path


integers = run_path(str(Path(__file__).with_name("check_integers.py")))
require = integers["require"]
eliminate = integers["eliminate"]
transpose = integers["transpose"]
extract = integers["extract"]

# Lower endpoint, alpha, beta, c, d, k in thousandths.
DATA = {
    5: (5900, 160, 234, 295, 1200, 415),
    6: (6200, 128, 203, 275, 1398, 534),
    7: (7000, 105, 170, 234, 1490, 660),
    8: (8000, 88, 140, 198, 1510, 755),
    9: (9000, 74, 119, 180, 1530, 880),
    10: (10000, 63, 101, 170, 1550, 1000),
    11: (11000, 55, 90, 134, 1300, 1000),
    12: (12000, 48, 80, 134, 1300, 1000),
    13: (13000, 42, 70, 134, 1300, 1000),
    14: (14000, 37, 62, 134, 1300, 1000),
    15: (15000, 33, 56, 134, 1300, 1000),
}


def positive_bernstein(p, depth=0):
    if min(p) > 0:
        return depth
    require(min(p[0], p[-1]) > 0 and depth < 16)
    left, right = [], []
    while p:
        left.append(p[0])
        right.append(p[-1])
        p = [(x+y)/2 for x, y in zip(p, p[1:])]
    return max(positive_bernstein(left, depth+1),
               positive_bernstein(right[::-1], depth+1))


def spectrum(l, r, a, b, c, d, k):
    m = l+1
    require(l <= r < m and min(a, b, c, d, k) > 0)
    require(b*m < 2 and (b-a)*m < F(3, 2))
    require(c < 1 and (1-F(2, m))**2 < (1-c)*(1+F(4, m)))
    # Multiply the difference by the positive denominator, degree t+1.
    t = l//2
    p = [F(0)]*(t+2)
    for j in range(t+1):
        even, odd = comb(l, 2*j), comb(l, 2*j+1)
        for i in range(t-j+1):
            factor = a**j * comb(t-j, i)*(a-b)**i*(2/r)**(t-j-i)
            p[i+j] += (r*r*a*c*odd - 8*even)*factor
            p[i+j+1] += (r*r*a*(c*k+d)*odd - 8*k*even)*factor
    return positive_bernstein([
        sum(p[i]*comb(j, i)/comb(t+1, i) for i in range(j+1))
        for j in range(t+2)])


def mass(q, a, c):
    # Certify the two tridiagonal matrices and both endpoint responses.
    for penalty in [F(0), c]:
        piv, rhs = [], []
        for i in range(q):
            di = 2-a-penalty*(i in (0, q-1))
            piv.append(di-(1/piv[-1] if i else 0))
            require(piv[-1] > 0)
            rhs.append((i == 0)-(i == q-1)+(rhs[-1]/piv[-2] if i else 0))
        val = F(0)
        for j in reversed(range(q)):
            val = (rhs[j]+val)/piv[j]
        require(0 < val < 1/(1-penalty))


def bordered(L, B, R):
    return [x+y for x, y in zip(L, B, strict=True)] + [
        x+y for x, y in zip(transpose(B), R, strict=True)]


def suggest(A, B, scale):
    # As in check_integers, the approximate split is verified from scratch.
    n = len(A)
    I, J = range(n), range(n, 2*n)
    L = R = H = [[A[i][j]-(i == j)*(scale//10**7) for j in I] for i in I]
    C = B
    zero = [0]*n
    for _ in range(8):
        mid = [[R[i][j]+L[i][j]-H[i][j] for j in I] for i in I]
        CT = transpose(C)
        T = ([mid[i]+CT[i]+C[i] for i in I] +
             [C[i]+L[i]+zero for i in I]+[CT[i]+zero+R[i] for i in I])
        S = eliminate(T, n)
        L, R, C = extract(S, I, I), extract(S, J, J), extract(S, I, J)
    return [[(A[i][j]+R[i][j]-L[i][j])//2 for j in I] for i in I]


def regular(q, a, b, c, d, k, scale):
    # State at a column is its q entries and two outgoing auxiliary values.
    n = q+2
    A = [[0]*n for _ in range(n)]
    B = [[0]*n for _ in range(n)]
    for i in range(q):
        A[i][i] = (2-a+b/2)*scale
        B[i][i] = -b*scale/4
        if i:
            A[i][i-1] = A[i-1][i] = -scale
    for h, i in enumerate([0, q-1]):
        j = q+h
        A[i][i] -= c*scale
        A[i][j] = A[j][i] = -scale
        A[j][j] = (4+2*k)/d*scale
        B[j][i] = scale
        B[j][j] = -k/d*scale
    require(all(v == int(v) for row in A+B for v in row))
    A = [list(map(int, row)) for row in A]
    B = [list(map(int, row)) for row in B]
    P = suggest(A, B, scale)
    Q = [[x-y for x,y in zip(row, p)] for row,p in zip(A,P)]
    edge = bordered(P, B, Q)
    require(edge == transpose(edge))
    eliminate(edge, 2*n)
    # Retain four ordinary columns at either side of each transition.
    for _ in range(4):
        P = eliminate(bordered(P, B, A), n)
        Q = eliminate(bordered(Q, transpose(B), A), n)
    return P, Q


def transition(q, s, left, right, b, d, k, delta, scale):
    # A longer next column adds an entry at the beginning. A shorter one
    # removes an entry at the end. Flag f is the broken endpoint.
    f = int(s < q)
    g = 1-f
    B = [[0]*(s+2) for _ in range(q+2)]
    for i in range(min(q,s)):
        B[i][i+1-f] = -b*scale/4
    B[q+g][g*(s-1)] = scale
    B[q+g][s+g] = -k/d*scale
    A = bordered(left, B, right)
    A[q+f][q+f] += (delta-k/d)*scale
    # New variable is the independent incoming value at the broken endpoint.
    row = [0]*len(A)
    row[q+2+f*(s-1)] = scale
    row[q+2+s+f] = -k/d*scale
    A = [r+[v] for r, v in zip(A, row)] + [row+[((4+k)/d+delta)*scale]]
    require(all(v == int(v) for r in A for v in r))
    require(A == transpose(A))
    eliminate([list(map(int, r)) for r in A], len(A))


def verify(l):
    r, a, b, c, d, k = [F(v, 1000) for v in DATA[l]]
    depth = spectrum(l, r, a, b, c, d, k)
    tau, nu = 4/d, 1/c+k/d
    z = tau*tau+4*tau*nu
    delta = (F(isqrt(int(10**12*z)), 10**6)-tau)/2
    require(delta > 0 and delta*(delta+tau) <= tau*nu)
    scale = (10**12)*lcm(*(v.denominator for v in (a, b/4, c, 1/d, k/d, delta)))
    ends = {}
    for q in (l, l+1):
        mass(q, a, c)
        ends[q] = regular(q, a, b, c, d, k, scale)
    for q, s in ((l, l+1), (l+1, l)):
        transition(q, s, ends[q][0], ends[s][1], b, d, k, delta, scale)
    return depth


if __name__ == "__main__":
    for l in range(5, 16):
        print("length", l, "subdivision depth", verify(l), flush=True)
    print("All spectrum, mass, regular and transition checks passed.")
