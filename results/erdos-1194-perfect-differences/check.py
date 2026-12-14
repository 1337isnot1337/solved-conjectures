"""Finite checks of the staggered tests and of the asymptotic exponent margins."""

from fractions import Fraction as F
from itertools import combinations, permutations, product


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


# Field F_7[X]/(X^4+X^3+1). The defining polynomial must have
# neither a monic linear divisor nor a monic quadratic divisor.
def check_field():
    for degree in (1, 2):
        for coeffs in product(range(7), repeat=degree):
            rem = [1, 0, 0, 1, 1]
            for i in range(4, degree - 1, -1):
                for j, c in enumerate(coeffs):
                    rem[i - degree + j] -= rem[i] * c
            require(any(x % 7 for x in rem[:degree]), coeffs)


def mul(x, y):
    z = [0] * 7
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            z[i + j] += a * b
    for i in (6, 5, 4):
        z[i - 4] -= z[i]
        z[i - 1] -= z[i]
    return tuple(a % 7 for a in z[:4])


def code(t, k):
    a, b, c = t
    u = (a + b, c, 1, k)
    v = (a - b, b + 2 * c, 1, k)
    # The two mixed-test inputs use different linear isomorphisms.
    mixed = mul(u[1:] + u[:1], v[::-1])
    return mul(u, u), mul(v, v), mixed


def stage(k):
    endpoints = []
    excluded = 0
    for prefix in product(range(-3, 4), repeat=k - 1):
        for top in range(1, 4):
            digits = prefix + (top,) + (0,) * (3 - k)
            if all(x % 3 == 0 for x in digits):
                excluded += 1
                continue
            n = sum(x * 7**i for i, x in enumerate(digits))
            parity = sum((x % 2) * 3**i for i, x in enumerate(digits))
            offset = sum((x % 2) * 7**i for i, x in enumerate(digits))
            index = 27 * k + sum((x % 3) * 3**i for i, x in enumerate(digits))
            tag = (4 * 108**2 + 1) * index + index**2
            tests = code(digits, k)
            for sign in (-1, 1):
                endpoints.append(((offset + sign * n) // 2, parity, tag, tests))
    return endpoints, excluded


def check_differences():
    prior = [set() for _ in range(3)]
    for k in (1, 2, 3):
        points, excluded = stage(k)
        current = [set() for _ in range(3)]
        full = set()
        for x, y in permutations(points, 2):
            low = tuple(x[i] - y[i] for i in range(3))
            # Comparing field differences alone allows more potential collisions
            # than comparing the individual digits of their encodings.
            fields = [tuple((a - b) % 7 for a, b in zip(u, v))
                      for u, v in zip(x[3], y[3])]
            full.add((*low, *fields))
            for i, pair in enumerate(combinations(fields, 2)):
                if k < 3:
                    current[i].add((*low, *pair))
                require((*low, *pair) not in prior[i], (k, x, y, i))
        expected = len(points) * (len(points) - 1)
        require(len(full) == expected, (k, len(full), expected))
        for old, new in zip(prior, current):
            old.update(new)
        print(f"level {k}: {len(points)//2} rows, {excluded} excluded, "
              f"{expected} distinct directed differences")


def check_exponents():
    c, guard, near, far = map(F, ("2.9999", "1.01", "0.0095", "0.035"))
    span = F("1.031")
    require(F("1.01")**3 < span, "lifetime")
    require(1 / (1 - near) < F("1.0098"), "two common tests")
    require(guard * (1 - near) > 1, "low equality")
    require(F("1.05") * (1 - far) > guard, "free prefix")
    require(c * (1 - far) > F("2.89"), "free suffix")
    require(span * (1 - far) < 1, "no test is common")
    require(F("0.56") / span > F("0.53") > F("0.51") * span, "ranks")
    for end, start in [("1.05", "1.09"), ("1.652", "1.71"), ("2.272", "2.35")]:
        require(F(end) * span < F(start), (end, start))
    require(F("2.882") < F("2.89"), "last test")
    require(c - guard - F("0.0061") > F("1.9837"), "available digits")
    require(3 - 2 * near - F("1.983") < F("0.999"), "medium range")
    require(3 - far - F("1.983") < F("0.999"), "far range")
    require((c - 2) * far - F("0.007") > F("0.02"), "short differences")
    require(F("0.99975") + F("2.00005") < F("2.99989") < c, "replacements")


if __name__ == "__main__":
    check_field()
    check_differences()
    check_exponents()
    print("All three pairs of shared tests separate levels. Exponent checks passed.")
