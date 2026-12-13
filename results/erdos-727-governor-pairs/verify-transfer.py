"""Finite checks for the carry transfer. Run under standard Python, including -O."""

def valuation(m, q):
    v = 0
    while m % q == 0:
        m //= q
        v += 1
    return v


def check():
    tested = 0
    rejected = 0
    boxes = 0
    binom = [1]
    for i in range(1, 2011):
        binom.append(binom[-1] * (4 * i - 2) // i)
    for m in range(2, 2001):
        middle = binom[m]
        r = m
        q = 2
        while r > 1:
            if r % q == 0:
                v = valuation(r, q)
                r //= q**v
                c = valuation(middle, q)
                if v == 1:
                    # Compare the box with exact divisibility, including the
                    # possible leading carry one level beyond the box.
                    power = q * q
                    box = True
                    while power <= m:
                        if 2 * (m % power) >= power:
                            box = False
                        power *= q
                    if (c == 0) != (box and 2 * m < power):
                        raise ArithmeticError(("box", m, q))
                    boxes += 1
                for j in range(1, min(10, (q - 1) // 2) + 1):
                    left = valuation(binom[m - j], q)
                    right = valuation(binom[m + j], q)
                    if (left, right) != (c + v, c):
                        raise ArithmeticError(("translation", m, q, j))
                    rejected += c < v
                    tested += 1
            q += 1
    print(f"Checked {tested} two-sided translations ({rejected} failures of "
          f"governorship at the given prime) and {boxes} digit boxes.")


def check_affine():
    primes = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)
    samples = ((2, 3, 5, -2, 3, 7), (4, -6, 9, 8, 7, -13),
               (1, 1, 1, 2, 1, 0), (3, 0, 6, 1, 4, 3), (6, 5, 2, 3, 5, 1))
    substitutions = periods = 0
    for a, b, c, d, u, v in samples:
        for p in primes:
            if (p - 1) % a or a * c * (a * d - b * c) % p == 0:
                continue
            for t in range(6, 150):
                n = p * t + (p - 1) * b // a
                if (a * n + b != p * (a * t + b)
                        or a * (c * n + d) != p * c * (a * t + b) + a * d - b * c
                        or u * n + v - p * (u * t + v) != u * ((p - 1) * b // a) - (p - 1) * v):
                    raise ArithmeticError(("affine substitution", n, t, p))
                substitutions += 1
        for q in primes[:5]:
            if a * u % q == 0:
                continue
            first = (-b * pow(a, -1, q)) % q
            for h in (2, 3, 4):
                for first_terms, last in ((1, 1), (3, -1), (0, 2)):
                    coeff = last + first_terms * sum(q**i for i in range(1, h - 1))
                    residues = {((u * (first + q * j) + v) * coeff) % (q**h)
                                for j in range(q**(h - 1))}
                    if len(residues) != q**(h - 1) or len({x % q for x in residues}) != 1:
                        raise ArithmeticError(("incomplete phase period", q, h, coeff))
                    periods += 1
    print(f"Checked {substitutions} affine substitutions and {periods} complete periods.")


if __name__ == "__main__":
    check()
    check_affine()
