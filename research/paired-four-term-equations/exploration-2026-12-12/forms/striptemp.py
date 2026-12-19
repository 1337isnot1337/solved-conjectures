"""Rational identities and exact matrix tests for STRIPS.md. Standard library."""

from fractions import Fraction as F
from math import comb, isqrt, lcm
from pathlib import Path
from runpy import run_path


integers = run_path(str(Path("check_integers.py")))
require = integers["require"]
eliminate = integers["eliminate"]
transpose = integers["transpose"]
extract = integers["extract"]

# Lower endpoint, alpha, beta, c, d, k in thousandths.
DATA = {
    5: (5825, 160, 234, 295, 1200, 415),
    6: (6000, '124.635', '165.361', '288.376', '1282.554', '281.962'),
    7: (7000, 105, 170, 234, 1490, 660),
    8: (8000, 88, 140, 198, 1510, 755),
    9: (9000, 74, 119, 180, 1530, 880),
    10: (10000, 63, 101, 170, 1550, 1000),
    11: (11000, 55, 90, 134, 1300, 1000),
    12: (12000, 48, 80, 134, 1300, 1000),
    13: (13000, 35, 59, 134, 1300, 1000),
    14: (14000, 30, 51, 134, 1300, 1000),
    15: (15000, 27, 45, 134, 1300, 1000),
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


def shifted_average(l, r, a, b, c, d, k, g):
    # Test the average of the unshifted and shifted cyclic sums in (5).
    require(2/r-b >= 5*g/4)

    def elementary(S, U):
        # Power sums of v_i, then of alpha*S+(2/r-beta*S)*v_i-gamma*S*v_i^2.
        cosines = [1, 1-2*U, 1-8*U+8*U*U]
        power = []
        for j in range(2*l+1):
            val = comb(2*j, j)+2*sum((-1)**(h*l)*comb(2*j, j-h*l)*cosines[h]
                                      for h in range(1,j//l+1))
            power.append(F(l*val, 4**j))
        elementary_values = [F(1)]
        sums = [0]
        poly = [F(1)]
        for j in range(1,l+1):
            out = [F(0)]*(len(poly)+2)
            for i, v in enumerate(poly):
                out[i] += a*S*v
                out[i+1] += (2/r-b*S)*v
                out[i+2] -= g*S*v
            poly = out
            sums.append(sum(x*y for x,y in zip(poly, power)))
            elementary_values.append(sum((-1)**(i-1)*sums[i]*elementary_values[j-i]
                                         for i in range(1,j+1))/j)
        return elementary_values[-2:]

    def test(S):
        e, f = elementary(S, 0)
        u, v = elementary(S, S)
        return l*r*r*(c+(c*k+d)*S)*f*v-4*S*(1+k*S)*(e*v+u*f)

    # Newton forward interpolation on the consecutive integers.
    vals = [test(i) for i in range(2*l+6)]
    p = [F(0)]*len(vals)
    term = [F(1)]
    t = 0
    while vals:
        for j, v in enumerate(term):
            p[j] += v*vals[0]
        vals = [y-x for x, y in zip(vals, vals[1:])]
        term = [(x-t*y)/(t+1) for x,y in zip([F(0)]+term, term+[F(0)])]
        t += 1
    require(p[:2] == [0,0])
    p = p[2:]
    m = len(p)-1
    return positive_bernstein([sum(p[i]*comb(j, i)/comb(m,i) for i in range(j+1))
                               for j in range(m+1)])


def spectrum(l, r, a, b, c, d, k, g):
    m = l+1
    require(l <= r < m and min(a, b, c, d, k) > 0)
    require((b+g)*m < 2 and (b+g-a)*m < 1)
    require(c < 1 and (1-F(2, m))**2 < (1-c)*(1+F(4, m)))
    if g:
        return shifted_average(l, r, a, b, c, d, k, g)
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



def assemble(l, long, short, a, b, c, d, k, g, delta, scale):
    L = long+short
    t = l*L+long
    size = t+2*(L+1)
    cols = [[] for _ in range(L)]
    M = [[0]*size for _ in range(size)]

    def put(i, j, x):
        y = x*scale
        require(int(y) == y)
        M[i][j] += int(y)
        if i != j:
            M[j][i] += int(y)

    for i in range(t):
        cols[i % L].append(i)
        put(i, i, 2-a+b/2+3*g/8)
        for h, w in [(1,-(b+g)/4), (2,g/16), (L,-1)]:
            if i+h < t:
                put(i, i+h, w)
    for side, off in enumerate((0, t-L)):
        start = t+side*(L+1)
        for j in range(L+1):
            v = start+j
            cols[(off+j-1) % L].append(v)
            put(v, v, 4/d+(delta if j in (0,L) else 0))
            if j:
                z = off+j-1
                put(z, z, -c)
                put(z, v, -1)
                put(z, v-1, 1)
                put(v, v, k/d)
                put(v-1, v-1, k/d)
                put(v, v-1, -k/d)
    return M, cols


def cuts(l, long, short, h, pad, scale, args):
    M, cols = assemble(l, long, short, *args, scale)
    for base, length in ((0, l+1), (long, l)):
        j = base+pad
        left = sum(cols[j:j+h], [])
        right = sum(cols[j+h:j+2*h], [])
        A, B = extract(M, left, left), extract(M, left, right)
        require(len(left) == h*(length+2) and A == extract(M, right, right))
        P = suggest(A, B, scale)
        Q = [[x-y for x,y in zip(row, p)] for row,p in zip(A,P)]
        edge = bordered(P, B, Q)
        require(edge == transpose(edge))
        eliminate(edge, len(edge))
        for i, u in enumerate(left):
            for j, v in enumerate(right):
                M[u][v] = M[v][u] = 0
                M[u][left[j]] -= P[i][j]
                M[right[i]][v] -= Q[i][j]
    order = sum(cols[pad+h:]+cols[:pad+h], [])
    require(sorted(order) == list(range(len(M))))
    require(M == transpose(M))
    eliminate(extract(M, order, order), len(M))
    return len(M)


def verify(l, pad=4):
    r, a, b, c, d, k = [F(v)/1000 for v in DATA[l]]
    g = F(77208, 10**6) if l == 6 else F(0)
    h = 2 if g else 1
    depth = spectrum(l, r, a, b, c, d, k, g)
    tau, nu = 4/d, 1/c+k/d
    z = tau*tau+4*tau*nu
    delta = (F(isqrt(int(10**12*z)), 10**6)-tau)/2
    require(delta > 0 and delta*(delta+tau) <= tau*nu)
    scale = (10**12)*lcm(*(v.denominator for v in (a, b/4, g/16, c, 1/d, k/d, delta)))
    for q in (l, l+1):
        mass(q, a, c)
    lengths = range(2*pad+2*h+1, 2*pad+3*h+1)
    dims = [cuts(l, u, v, h, pad, scale, (a,b,c,d,k,g,delta))
            for u in lengths for v in lengths]
    return depth, dims


if __name__ == "__main__":
    for l in range(5, 16):
        print("length", l, "depth and sizes", verify(l), flush=True)
    print("All spectrum, mass and two-cut checks passed.")
