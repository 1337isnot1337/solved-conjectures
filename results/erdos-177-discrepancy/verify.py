"""Exact finite cross-checks for the proofs. No floating-point Fourier sums."""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd


def check(condition, witness):
    if not condition:
        raise ArithmeticError(witness)


def overlap_test():
    # Measure intersections directly by endpoint lengths, including the seam.
    count = 0
    for u in (lambda q: F(1, 5*q), lambda q: F(1, 6 + 3*(q >= 8))):
        for q, d in combinations(range(1, 19), 2):
            a, b = u(q)/q, u(d)/d
            length = F(0)
            for i, j in product(range(q), range(d)):
                if gcd(i, q) != 1 or gcd(j, d) != 1:
                    continue
                delta = (F(i, q) - F(j, d)) % 1
                gap = min(delta, 1 - delta)
                length += max(0, min(2*a, 2*b, a + b - gap))
            check(length <= 8*u(q)*u(d), (q, d, a, b, length))
            count += 1
    return count


def stopped_test():
    # A cylinder with one final censored digit is an interval between
    # adjacent linear-fractional images. Use its endpoints to get the mass.
    count = 0
    for scale in (4, 16, 64, 256):
        mass = F(0)
        todo = [(0, 1, 1, 0)]
        while todo:
            p, q, r, s = todo.pop()

            def tail(cutoff):
                j = (cutoff - s + q - 1)//q
                return abs(F(p, q) - F(j*p + r, j*q + s))

            near, far = tail(scale), tail(4*scale)
            mass += near
            check(0 < 2*far <= near, (scale, p, q, r, s))
            count += 1
            for digit in range(1, (scale - s + q - 1)//q):
                todo.append((digit*p + r, digit*q + s, p, q))
        check(mass == 1, (scale, mass))
    return count


def digit_test():
    # The two matrices in FIXED-STEP, applied to a two-entry column.
    def digit(j, v):
        return (v[j], (-1)**j * v[j])

    def direct(n):
        return (-1)**(n & (n >> 1)).bit_count()

    count = 0
    for n in range(1, 9):
        size = 2**n
        blocks = {}
        for u in range(8):
            column = (direct(u), (-1)**u * direct(u))
            rows = [[], []]
            for k in range(size):
                v = column
                for j in reversed(range(n)):
                    v = digit((k >> j) & 1, v)
                m = size*u + k
                check(v == (direct(m), (-1)**m * direct(m)), (n, u, k, v))
                for i in range(2):
                    rows[i].append(v[i])
            blocks[u] = rows
        if n % 2 == 0:
            check(sum(blocks[0][0]) == 2**(n//2), n)

        # Push-forward at each lag via direct, non-cyclic block correlations.
        for u, rows in blocks.items():
            for i, row in enumerate(rows):
                for h in range(size//2):
                    lhs = sum(a*b for a, b in zip(row, row[2*h:]))
                    rhs = 0
                    for j in range(2):
                        half = [direct(m) * (-1)**(j*m)
                                for m in range(size*u//2, size*(u+1)//2)]
                        rhs += sum(a*b for a, b in zip(half, half[h:]))
                    check(lhs == rhs, (n, u, i, h, lhs, rhs))
                    count += 1
    return count


if __name__ == "__main__":
    print(overlap_test(), "reduced-arc pairs")
    print(stopped_test(), "stopped continued-fraction cells")
    print(digit_test(), "automatic block and lag checks")
