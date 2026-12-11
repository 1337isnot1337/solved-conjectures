#!/usr/bin/env python3
"""Integer Bernstein certificate for the four-block spread bound."""
from itertools import product
from math import comb, factorial


def value(beta, r, s, v, side):
    d = 4 - beta
    n = 5*d
    x = r*s*d
    p = 5*(1-r) + 2*x + side*r*(1-s)*n
    y = 2*x + v*(n-p-3*x)
    z = n-p-x-y
    w = 100*d - beta*x*x
    a = beta*(p+x)-n
    b = beta**2*x*(p-y) - beta*p*(n-p) - beta*x*(n-x-2*y)
    c = beta**2*x*((2*p+z-beta*p)*y - p*z)
    d0 = beta**3*p*x*y*z
    A = 8*b-3*a*a
    B = 8*c-4*a*b+a**3
    C = 256*d0-64*a*c+16*a*a*b-3*a**4
    # Norm of T*j**2+H*j+R modulo j**3+U*j+V.
    T, H, R = A+20*w, 6*B, C+8*A*w+16*w*w
    U, V = A+4*w, 2*B
    D, F = R-T*U, H*U+T*V
    det = R*(D*D+H*F) + T*V*(H*D+T*F) + H*V*(T*D-H*H)
    q, rem = divmod(det, 65536*beta**3)
    assert rem == 0
    return q


def transform(n, offset=0, num=1, den=1):
    # Integer multiples of the Bernstein coefficients on [0, num/den]
    # of each Lagrange basis polynomial at nodes offset through offset+n.
    columns = []
    for i in range(n+1):
        a = [(-1)**(n-i)*comb(n, i)]
        for j in range(n+1):
            if i != j:
                m = (j+offset)*den
                a = [(num-m)*u-m*w for u, w in zip([0]+a, a+[0])]
        columns.append([c*factorial(k)*factorial(n-k) for k, c in enumerate(a)])
    return list(zip(*columns))


def apply_last(values, matrix):
    # Move the transformed axis to the front.
    n = len(matrix)
    rows = [values[i:i+n] for i in range(0, len(values), n)]
    return [sum(x*y for x, y in zip(row, weight)) for weight in matrix for row in rows]


degrees = (21, 12, 12, 8)
grid = [range(n+1) for n in degrees]


def compute(side):
    values = [value(i+1, r, s, v, side) for i, r, s, v in product(*grid)]
    for degree in degrees[:0:-1]:
        values = apply_last(values, transform(degree))
    return apply_last(values, transform(degrees[0], 1, 7, 50))


def bisect(values, axis):
    # De Casteljau subdivision with a common positive scale 2**degrees[axis].
    width = degrees[axis]+1
    step = 1
    for degree in degrees[axis+1:]:
        step *= degree+1
    low, high = [0]*len(values), [0]*len(values)
    for i in range(0, len(values), step*width):
        for j in range(i, i+step):
            row = values[j:j+step*width:step]
            for k in range(width):
                low[j+k*step] = row[0] << (width-1-k)
                high[j+(width-1-k)*step] = row[-1] << (width-1-k)
                row = [a+b for a, b in zip(row, row[1:])]
    return low, high


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    left, right = bisect(compute(0), 1)
    bottom, top = bisect(right, 2)
    # Keep positivity even when r or s lies on an internal cut.
    for box, r, s in [(left, 12, 0), (bottom, 0, 12), (top, 0, 0), (compute(1), 12, 0)]:
        assert min(box) >= 0
        assert any(c > 0 and j == r and k == s
                   for c, (_, j, k, _) in zip(box, product(*grid)))
    print(f"Certified four boxes with {len(left)} coefficients each.")


if __name__ == "__main__":
    main()
