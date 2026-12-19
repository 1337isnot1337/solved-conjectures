"""Expand four.md as an integer polynomial in the upper left 3 by 3 block."""
from itertools import permutations


class Poly(dict):
    def __add__(self, y):
        value = self.copy()
        for key, coefficient in (y if isinstance(y, Poly) else {0:y}).items():
            value[key] = value.get(key, 0) + coefficient
        return Poly({k:v for k,v in value.items() if v})

    __radd__ = __add__

    def __mul__(self, y):
        value = {}
        for i, a in self.items():
            for j, b in (y if isinstance(y, Poly) else {0:y}).items():
                # Base five is carry-free through total degree four.
                value[i+j] = value.get(i+j, 0) + a*b
        return Poly({k:v for k,v in value.items() if v})

    __rmul__ = __mul__

    def __sub__(self, y):
        return self + (-1)*y


def centering(A):
    n = len(A)
    rows, cols = list(map(sum, A)), list(map(sum, zip(*A)))
    return [[n*n*x - n*rows[i] - n*cols[j] + sum(rows)
             for j,x in enumerate(row)] for i,row in enumerate(A)]


def norm(A):
    return sum(x*x for row in A for x in row)


def verify():
    X = [[Poly({5**(3*i+j):1}) for j in range(3)] for i in range(3)]
    for row in X:
        row.append((-1)*sum(row))
    X.append([(-1)*sum(col) for col in zip(*X)])
    cells = [(i,j) for i in range(4) for j in range(4)]
    T, H = norm(X), sum(x*x*x for row in X for x in row)
    B = [[1+x for x in row] for row in X]
    X2 = [[x*x for x in row] for row in X]
    Q = norm(X2)
    W2 = sum(sum(row)*sum(row) for row in X2+list(zip(*X2)))
    V = norm([[sum(x*y for x,y in zip(r,s)) for s in X] for r in X])
    twice_F = 8*(T+H)-W2
    G = 8*(T+H)-T*T+W2
    assert 2*G == sum(B[i][j]*B[k][l]*(X[i][j]-X[k][l])*(X[i][j]-X[k][l])
                      for i,j in cells for k,l in cells if i != k and j != l)
    L = 30*V+19*T*T-84*W2+144*Q
    signs = [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
    C4 = [[sum(signs[i][a]*signs[j][b]*X[i][j] for i,j in cells)
           for b in range(3)] for a in range(3)]
    assert norm(centering([[x*x for x in row] for row in C4])) == 576*L
    Z16 = 16*Q-4*W2+T*T
    assert norm(centering(X2)) == 16*Z16

    # At the midpoint, P'' = E sum_{i != k} X_i X_k (2+X_l)(2+X_m)/4.
    total = Poly()
    for p in permutations(range(4)):
        xs = [X[i][p[i]] for i in range(4)]
        for i,j,k,l in permutations(range(4)):
            if k < l:
                total += xs[i]*xs[j]*(2+xs[k])*(2+xs[l])
    assert 40*total == 13*twice_F+25*G+4*L+16*(T+H)+9*Z16
    print("Order 4 polynomial identities passed in nine free variables.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    verify()
