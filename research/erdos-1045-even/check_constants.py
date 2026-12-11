"""Rational enclosures for the 100000-point tree exclusion. No numerical optimization."""
from fractions import Fraction as Q


def require(name, test):
    if not test:
        raise ArithmeticError(name)
    print("PASS", name)


def log_bounds(x):
    """Sum the atanh series after reduction to [1, 2]."""
    if x < 1:
        raise ValueError(x)
    if x > 2:
        a, b = log_bounds(x / 2)
        c, d = log_bounds(Q(2))
        return a + c, b + d
    t = (x - 1) / (x + 1)
    a = 2 * sum(t**j / j for j in range(1, 32, 2))
    return a, a + 2 * t**33 / (33 * (1 - t*t))


def sin_lower(x):
    return x - x**3 / 6


def check():
    # Use 3.14159 < pi < 3.14160. Square to check the square-root estimates.
    lo, hi = Q("3.14159"), Q("3.14160")
    n, delta, a, beta, b, m = 100000, Q(".009"), Q(".006"), Q(".00002"), Q(".0105"), 334
    r, R = 1 - delta, 1 + delta
    require("root lower bounds", 316**2 < n and 774**2 < 6*n)
    disp = Q(1, n) + (1 + Q(1, n)) * (2*hi / 774 + hi / n)
    require("boundary displacement", disp < Q(".0082"))
    require("annulus", Q(".0082") + 2*Q(1, n) < delta)
    require("angular errors", Q(".0082") < sin_lower(delta) and 1/(r*n) < sin_lower(beta))
    energy = 4/lo**2 * (1 + log_bounds(Q(m))[1] + 2/(a*m)**2) + log_bounds(R/r)[1]/(lo*a)
    require("Dirichlet integral", energy < 4)
    require("arc discrepancy", (beta + a/2 + delta)/lo + Q(2, 316) < b)
    ratio_log = 2*delta + 2*delta**2/(1-delta**2) * (hi*R + delta)
    require("radial velocity ratio", ratio_log < log_bounds(Q("1.02"))[0])
    upper = (R * Q("1.02"))**2 / 2
    require("active Hessian bound", upper < Q(".530"))
    x = Q(".1")
    s = max(4*delta*R**2/r**4 * (x/sin_lower(x))**2, (delta/(r*sin_lower(x)))**2)
    require("kernel parameter", s < Q(".04"))
    k = Q(".96") / Q("1.04")**2
    require("kernel coefficient", k > Q(".887"))
    q = Q(".44")
    angle = lo * (Q(".5") - b - q)
    require("both color blocks", 0 < angle < 1 and 1 - angle**2/2 + angle**4/24 < 1/R)
    integral = log_bounds(1 + q/b)[0] + b/(q+b) - 1
    lower = 2/hi**2 * (integral - 1/(2*b*n)) + (q - Q(1, n))**2/3
    require("opposite-color sum", lower > Q(".625"))
    require("strict contradiction", Q(".887") * Q(".625") > Q(".530"))


if __name__ == "__main__":
    check()
