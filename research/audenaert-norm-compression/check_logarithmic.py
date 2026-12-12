"""Polynomial identities in LOGARITHMIC.md. Requires SymPy."""

from sympy import ZZ
from sympy.polys.rings import ring


def main():
    _, x, y, t = ring("x,y,t", ZZ)
    X, Y = (1 + x) * (1 + t*x), (1 + y) * (1 + t*y)
    D, E = (1 + x) * (1 + y), (1 + t*x) * (1 + t*y)
    K = x**3*Y + y**3*X
    M = ((x + y + (1 + t)*x*y) *
         (2*t*x*x*y*y + (1 + t)*x*y*(x + y) + x*x + y*y))
    assert M == (x + y)*x*y*X*Y + (1 - x*y*t)*K
    print("Column square coefficient verified")

    # V = diag(v1, v2), R1 = t^2 v1 and R2 = v2.
    # r1 and r2 below are t R1 and t R2 to keep integer coefficients.
    r1, r2 = t**3*(x + y)*D, (x + y)*E
    a = (1 + t)*(x + y)*D*E*K
    b = a*t + (r1 + r2)*M
    L = (1 + t)*t*D*E*K + (t**3*D + E)*M
    assert b == (x + y)*L
    P, Q = [y**3*X, x**3*Y], [x**3*Y, y**3*X]
    r = [(x + t*y)*(1 + x)*(1 + t*y),
         (t*x + y)*(1 + t*x)*(1 + y)]
    w = [(y - t*x)*(1 + x)*(1 + t*y),
         (x - t*y)*(1 + t*x)*(1 + y)]
    J = (2*t*t*x*x*y*y + 2*t*(1 + t)*x*y*(x + y)
         + (1 + t*t)*x*y + t*(x + y)**2)
    for i in range(2):
        for j in range(2):
            # Multiply the asserted matrix identity by b K^2.
            lhs = (r[i]*b*K*K if i == j else K*0)
            lhs -= (-1)**(i + j)*(1 + t)*x*x*y*y*X*Y*b*K
            lhs -= a*(r1*P[i]*P[j] + r2*Q[i]*Q[j])
            lhs -= (t*t*(x + y)**2*D*E)*M*K*K
            assert lhs == (x + y)*J*w[i]*w[j]*K*K
    print("All four entries of the rank-one remainder verified")


if __name__ == "__main__":
    main()
