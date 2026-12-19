"""Finite checks for the overlap-one continuation. Python standard library."""
import cmath
from itertools import product
from math import comb, cos, exp, factorial, gamma, log, pi, sin
from pathlib import Path
import runpy


def require(truth):
    if not truth:
        raise ArithmeticError("failed consistency check")


def rows(a, b, c, count):
    d = a + b + c
    u = [1]
    out = []
    for n in range(count):
        out.append(sum(u))
        if n == count - 1:
            break
        y = [0] * (len(u) + a)
        weights = []
        for k, val in enumerate(u):
            bias = comb(d*n + 2*b + c-k, b)
            weights.append(bias * comb(k + 2*a+c, a+c))
            for j in range(k+a+1):
                y[j] += val * bias * comb(j+a, a) * comb(k+a-j+c-1, c-1)
        require(all(x > 0 for x in y))
        require(all(x < z for x, z in zip(weights, weights[1:])))
        require(sum(x*w for x, w in zip(u, weights)) == sum(y))
        require(all(u[k] * y[k+1] >= u[k+1] * y[k]
                    for k in range(len(u)-1)))
        u = y
    for i, m in enumerate(out[2:]):
        for h in (a, b):
            require(m*out[i]*comb(d*i+2*h+c, h) >=
                    out[i+1]**2*comb(d*(i+1)+2*h+c, h))
    return out


def numeric_contour(a, b, c):
    # A finite Taylor polynomial still satisfies the moving-radius identity.
    d = a+b+c
    p = a+b
    ell = d+2
    L = (gamma(1+a/c)*gamma(1+b/c)/gamma(2+p/c) /
         (factorial(a)*factorial(b))**(1/c))
    coeff = [m / factorial(d*(n+1)+1)
             for n, m in enumerate(rows(a, b, c, 12))]

    def F(z):
        v = 0
        for coeff_i in reversed(coeff):
            v = v*z + coeff_i
        return v

    def radius(q):
        return (c*q/L)**c

    def height(q, x):
        return d*x**(p/d)*q**(c/d)

    def H(q, x):
        R, t = radius(q), height(q, x)
        def integrand(theta):
            z = t * cmath.exp(1j*theta/d)
            return (F(R*cmath.exp(1j*theta))*z**ell*cmath.exp(-z)).real
        # Composite Simpson quadrature on the positive half of the circle.
        N = 1024
        terms = sum((2 + 2*(j % 2))*integrand(pi*j/N) for j in range(1, N))
        return (terms + integrand(0) + integrand(pi))*p/(3*N*d)

    def derivative(q, x):
        R, t = radius(q), height(q, x)
        return (c*p/(pi*d*q) * F(-R) * t**ell *
                exp(-t*cos(pi/d))*sin(ell*pi/d-t*sin(pi/d)))

    for q, x in ((0.6, 0.9), (1.10, 0.7), (1.5, 1.75)):
        step = 0.00001
        diff = (H(q+step, x)-H(q-step, x))/(2*step)
        deriv = derivative(q, x)
        require(abs(diff-deriv) < 3e-6*max(1.0, abs(deriv)))
    return 3


def main():
    old = runpy.run_path(str(Path(__file__).with_name("diagnostics.py")))
    total = 0
    for a, b, c in product(range(1, 5), range(1, 5), range(1, 12)):
        out = rows(a, b, c, 12)
        require(out == old["packing_counts"](a, b, c, 12))
        total += len(out)
    print("integer counts", total)
    count = 0
    for c, p in product(range(3, 41), range(2, 100)):
        d = c+p
        uc, ud = cos(pi/c), cos(pi/d)
        tau = (ud/uc)**(d/p)
        alpha = d*log(ud) - c*log(uc)
        require(tau > 1 and d*ud - c*uc > p)
        require(abs(uc*tau-exp(alpha/p)) < 1e-12)
        require(abs(ud*tau**(c/d) - uc*tau) < 1e-12)
        if p >= 2*c:
            require(alpha > -p*log(cos(pi/p)))
        count += 1
    print("angular parameter pairs", count)
    print("numerical radius derivatives", sum(numeric_contour(*t) for t in
          ((1, 1, 3), (1, 2, 4), (2, 4, 3), (3, 5, 4))))


if __name__ == "__main__":
    main()
