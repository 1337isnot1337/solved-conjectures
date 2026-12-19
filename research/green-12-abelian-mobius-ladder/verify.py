"""Supplementary exact checks for the spectral estimate and count identities."""

from fractions import Fraction as F
from itertools import product
from math import prod


def require(statement):
    if not statement:
        raise ArithmeticError("failed exact check")


def constants():
    c = F(7, 10)
    require(c**4 < F(76, 100)**5)
    require(F(5**5, 6**6) < F(59, 100)**5)
    require(F(135, 100) < F(11, 8))

    # Values and logarithmic derivatives for the two tangents.
    u = F(1, 10)
    b = c**3 * (c - u) * (1 + c - 2*u)
    require(b == F(3087, 10000))
    require((1-u)/(5*u) - 1 == F(4, 5))
    require(1 - u - F(4, 5)*u == F(41, 50))
    require((1/(c-u) + 2/(1+c-2*u))/5 == F(3, 5))
    require(1 + F(3, 5)*u == F(53, 50))
    require(u < F(632, 1000)**5 and b < F(791, 1000)**5)
    for t in (F(0), c/2):
        bound = (632*(41+40*t) + 791*(53-30*t))/50000
        require(bound < F(11, 8))
    require(F(11, 8)**5 < 5)

    # Perturbed finite-field graph in the landing page.
    q = 65536
    require(F(21, 20)/(1-F(1, 20*q))**2 < F(11, 10))
    require(F(21, 20)/(q-F(1, 20)) < F(9, 80)**5)
    require(F(11, 10)**4 * F(21, 10) < F(63, 50)**5)
    require(F(9, 80) + F(63, 50) < F(11, 8))


def rung_trace(n, a, k, signs=False):
    # Count closed walks with their accumulated increment in Z/n.
    steps = {r: [(s, (b-r) % n) for s in a for b in a if (r+s-b) % n in a]
             for r in a}
    trace = [0]*n
    for start in a:
        mass = {(start, 0): 1}
        for _ in range(k):
            new = {}
            for (r, x), m in mass.items():
                for s, d in steps[r]:
                    key = (s, (x+d) % n)
                    new[key] = new.get(key, 0) + m
            mass = new
        for x in range(n):
            trace[x] += mass.get((start, x), 0)
    if signs:
        require(n % 2 == 0)
        return sum((-1)**x * t for x, t in enumerate(trace))
    return n * trace[0]


def direct(n, a, k):
    # Fix the first row variable at zero by translation. Count the possible
    # column variables independently for each of the k remaining triples.
    ways = {(i, j): sum((z+i) % n in a and (z+j) % n in a for z in a)
            for i, j in product(range(n), repeat=2)}
    ans = 0
    for tail in product(range(n), repeat=k-1):
        row = (0,) + tail
        ans += prod(ways[(row[i-1]-row[i]) % n, (row[(i+1) % k]-row[i]) % n]
                    for i in range(k))
    return n * ans


def cases():
    require(rung_trace(6, {0, 1, 2, 3}, 5, signs=True) == -22)
    count = covered = 0
    for n in range(2, 9):
        for mask in range(1, 1 << n, 2):  # subsets containing zero
            a = {i for i in range(n) if (mask >> i) & 1}
            p = F(len(a), n)
            energy = sum(sum((z+i) % n in a for z in a)**2 for i in range(n))
            x = F(n*energy, len(a)**4) - 1
            for k in ([5, 7] if n <= 5 else [5]):
                v = rung_trace(n, a, k)
                require(v == direct(n, a, k))
                count += 1
                # s^4 <= x gives a sufficient rational test without radicals.
                if x <= (F(7, 10)*p)**4:
                    lower = (1+x)**(k-5)*((1+x)**5 - F(11, 8)**5*x)
                    require(F(v, n**(2*k)) >= p**(3*k)*lower >= p**(3*k))
                    covered += 1
    print(f"{count} count comparisons, {covered} spectral bound checks")


if __name__ == "__main__":
    constants()
    cases()
    print("Exact checks passed")
