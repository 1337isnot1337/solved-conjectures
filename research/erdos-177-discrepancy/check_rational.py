"""Exact finite checks for RATIONAL.md. Run with python3 -I -O -B check_rational.py."""
from fractions import Fraction
from math import factorial, gcd


def require(condition, witness):
    if not condition:
        raise ArithmeticError(witness)


def test_fibers():
    total = 0
    for n in range(1, 61):
        weights = [(1 + (k * k + 5 * k) % 17) for k in range(n)]
        mass = sum(weights)
        previous = [Fraction(1)] * n
        for j in range(1, 10):
            fibers = {}
            for k in range(n):
                fibers.setdefault(k * factorial(j) % n, []).append(k)
            largest = 0
            expectation = Fraction(0)
            for fiber in fibers.values():
                largest += max(weights[k] for k in fiber)
                subtotal = sum(weights[k] for k in fiber)
                for k in fiber:
                    w = Fraction(weights[k], subtotal)
                    require(w <= previous[k], (n, j, k, w, previous[k]))
                    previous[k] = w
                    expectation += weights[k] * w
            require(expectation / mass >= Fraction(largest, mass)**2, (n, j))
            total += 1
    return total


def test_spectra():
    frequencies = 0
    lags = 0
    for m in range(1, 25):
        for b in range(1, 10):
            n = m * b
            # Any periodic signs will do. Include negative lags and phase wrap.
            x = [(-1)**((k*k + 3*k + k.bit_count()) % 7) for k in range(n)]
            blocks = [x[j*m:(j+1)*m] for j in range(b)]
            for ell in range(b):
                for a in range(m):
                    # In Z[X]/(X^n-1), compare the scalar Fourier numerator
                    # to the phase-weighted sum of block Fourier numerators.
                    k = ell + a*b
                    direct = [0] * n
                    aligned = [0] * n
                    for i, sign in enumerate(x):
                        direct[(-i*k) % n] += sign
                    for j, block in enumerate(blocks):
                        for r, sign in enumerate(block):
                            aligned[(-j*ell*m - r*k) % n] += sign
                    require(direct == aligned, (m, b, ell, a))
                    frequencies += 1
            # Summing over a forces the congruence for the block lag.
            for h in range(-n, n+1):
                direct = sum(x[i] * x[(i+h) % n] for i in range(n))
                aligned = 0
                for s in range(m):
                    lag, r = divmod(h+s, m)
                    for j in range(b):
                        aligned += blocks[j][s] * blocks[(j+lag) % b][r]
                require(direct == aligned, (m, b, h))
                lags += 1
    return frequencies, lags


def test_projection():
    count = 0
    for m in range(1, 41):
        for k in range(1, 41):
            for start in range(m):
                retained = [i for i in range(m) if k*(i-start) % m == 0]
                size = gcd(k, m)
                require(len(retained) == size, (m, k, start))
                # Exact Gram inequality for the retained coordinates.
                vectors = [(i-2, i*i % 5, (i+k) % 7) for i in retained]
                left = sum(sum(col)**2 for col in zip(*vectors))
                right = size * sum(t*t for v in vectors for t in v)
                require(left <= right, (m, k, start, left, right))
                count += 1
    return count


if __name__ == "__main__":
    print(test_fibers(), "conditional-weight checks")
    frequencies, lags = test_spectra()
    print(frequencies, "Fourier numerator checks")
    print(lags, "lag checks")
    print(test_projection(), "retained fiber and Gram checks")
