"""Exact finite certificates for INTEGER-RATIOS.md. Python 3, no dependencies."""

from fractions import Fraction


# Coefficients of p in ascending powers of sin^2(pi theta), in units 1/100000.
COEFFICIENTS = {
    5: (21399, -26765, -10755),
    6: (16945, -24942),
    7: (13479, -19831),
    8: (10933, -16103),
    9: (9000, -13000),
    10: (7600, -11000),
    11: (6400, -9800),
    12: (3100, -1000),
    13: (2740, -900),
    14: (2400, -800),
    15: (2150, -800),
}
D = 10**12


def require(test):
    if not test:
        raise ArithmeticError("invalid certificate")


def check_mass(b):
    # Solve the tridiagonal system on the right hand side (1,0,...,0,-1).
    r = 2 - Fraction(COEFFICIENTS[b][0], 100000)
    piv, rhs = [], []
    for i in range(b):
        piv.append(r - (1 / piv[-1] if i else 0))
        require(piv[-1] > 0)
        rhs.append((i == 0) - (i == b - 1) + (rhs[-1] / piv[-2] if i else 0))
    v = [Fraction(0)] * (b + 1)
    for j in reversed(range(b)):
        v[j] = (rhs[j] + v[j + 1]) / piv[j]
    require((b - 2)**2 * (v[0] - v[b-1]) < 2*b*(b + 4))


def coefficients(b):
    # p(z) = x + y (2-z-1/z)/4 + w ((2-z-1/z)/4)^2, scaled by D.
    x, y, w = (*COEFFICIENTS[b], 0)[:3]
    f, rem = divmod(D, 16 * 100000)
    require(rem == 0)
    return [f*(16*x + 8*y + 6*w), -4*f*(y + w), f*w]


def assemble(b, s, N):
    n = b*N + s
    p = coefficients(b)
    total = n - 1 + 2*(n - b)
    A = [[0]*total for _ in range(total)]
    columns = [[] for _ in range(N)]
    for i in range(n - 1):
        columns[i % N].append(i)
        A[i][i] = b*(2*D - p[0])
        for j, t in [(1, -b*p[1]), (2, -b*p[2]),
                     (N, -(b-s)*D), (N+1, -s*D)]:
            if i + j < n - 1:
                A[i][i+j] += t
                A[i+j][i] += t

    # H^T p H, with H the unnormalized moving sum of width b.
    kernel = [sum(p[abs(j)] * max(0, b - abs(d - j)) for j in range(-2, 3))
              for d in range(b + 2)]
    require(all(x % 2 == 0 for x in kernel))
    for side in range(2):
        offset = n - 1 + side*(n - b)
        for i in range(n - b):
            d, u = i//b + 1, offset + i
            z = (n-d if side else d) - 1
            columns[z % N].append(u)
            A[z][u] = A[u][z] = 2*D
            A[u][u] = D + b*kernel[0]//2
            for j in range(1, min(b+2, n-b-i)):
                A[u][u+j] = A[u+j][u] = b*kernel[j]//2
    return A, columns


def transpose(A):
    return [list(row) for row in zip(*A, strict=True)]


def extract(A, I, J):
    return [[A[i][j] for j in J] for i in I]


def eliminate(A, count):
    """A rigorous lower bound for the Schur complement in integer units.

    Only the upper triangle is read. At each step, floor each subtrahend
    then compensate at every affected diagonal by the size of the support.
    """
    size = len(A)
    for k in range(count):
        row = A[k]
        p = row[k]
        require(p > 0)
        indices = [i for i in range(k+1, size) if row[i]]
        for h, i in enumerate(indices):
            c = row[i]
            target = A[i]
            target[i] -= len(indices)
            for j in indices[h:]:
                target[j] -= c * row[j] // p
    return [[A[min(i, j)][max(i, j)] for j in range(count, size)]
            for i in range(count, size)]


def split(A, B):
    """Find a suggested split by eliminating the middle of successively
    doubled paths. The two final positivity tests certify it independently.
    """
    m = len(A)
    H = [[v - (i == j)*(D//10000) for j, v in enumerate(row)]
         for i, row in enumerate(A)]
    L = R = H
    C = B
    z = [0]*m
    I, J = range(m), range(m, 2*m)
    for _ in range(6):
        mid = [[R[i][j]+L[i][j]-H[i][j] for j in I] for i in I]
        CT = transpose(C)
        T = ([mid[i]+CT[i]+C[i] for i in I] +
             [C[i]+L[i]+z for i in I] + [CT[i]+z+R[i] for i in I])
        S = eliminate(T, m)
        L, R, C = extract(S, I, I), extract(S, J, J), extract(S, I, J)
    return [[(A[i][j]+R[i][j]-L[i][j])//2 for j in I] for i in I]


def certify(b, s, N):
    h = len(COEFFICIENTS[b])-1
    M, cols = assemble(b, s, N)
    left = sum(cols[s:s+h], [])
    right = sum(cols[s+h:s+2*h], [])
    A, B = extract(M, left, left), extract(M, left, right)
    require(len(A) == 3*b*h and extract(M, right, right) == A)
    P = split(A, B)
    I = range(len(A))
    Q = [[A[i][j]-P[i][j] for j in I] for i in I]
    BT = transpose(B)
    edge = [P[i]+B[i] for i in I] + [BT[i]+Q[i] for i in I]
    require(edge == transpose(edge))
    eliminate(edge, len(edge))

    for i, u in enumerate(left):
        for j, v in enumerate(right):
            M[u][v] = M[v][u] = 0
            M[u][left[j]] -= P[i][j]
            M[right[i]][v] -= Q[i][j]
    order = sum(cols[s+h:] + cols[:s+h], [])
    require(sorted(order) == list(range(len(M))))
    require(M == transpose(M))
    eliminate(extract(M, order, order), len(M))
    return len(M)


def run():
    sizes = []
    for b in range(5, 16):
        check_mass(b)
        h = len(COEFFICIENTS[b])-1
        for s in range(b):
            for j in range(h):
                sizes.append(certify(b, s, s + 2*h + 2 + j))
        print(f"b={b}: {b*h} base lengths checked", flush=True)
    print(f"{len(sizes)} splits, maximum dimension {max(sizes)}. All tests passed.")


if __name__ == "__main__":
    run()
