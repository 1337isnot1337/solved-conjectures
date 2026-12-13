"""Exact finite checks of the row calculation in polynomial.md. Standard library."""

from collections import Counter
from math import comb


def require(condition, data):
    if not condition:
        raise ArithmeticError(data)


def binary_product(a, b, c, n):
    """t^a (1+t)^b (1+t+t^2)^c modulo t^n, encoded by coefficient bits."""
    mask = (1 << n) - 1
    y = (1 << a) & mask
    step = 1
    while b or c:
        if b & 1:
            y = (y ^ (y << step)) & mask
        if c & 1:
            y = (y ^ (y << step) ^ (y << (2 * step))) & mask
        b >>= 1
        c >>= 1
        step *= 2
    return y


def two_blocks():
    # P1 = 1+t, P2 = 1+t+t^2. Order the degree-two tie this way.
    # Type 1 uses bits 0..5. Type 2 uses bits 6..17.
    # Its test only needs bits 0..14, so 32768 rows suffice.
    n = 1 << 15
    probes = [(a, b, c) for a in (0, 31, 4097) for b in (0, 43, 2*n + 15437)
              for c in (0, 1025, 3*n + 24000)]
    forced = 0
    for a, b, c in probes:
        cache = {}
        count = 0
        for j in range(n):
            x, u, v = j % 4, (j >> 6) % 8, (j >> 9) % 8
            first = (c == 0 and (b // 4 + x) % 4 == 0 and (j-a) % 16 >= 8)
            second = ((b // 4096 + u) % 8 == 0 and (c // 4096 + v) % 8 == 0
                      and (j-a) % n >= 16384)
            if not (first or second):
                continue
            count += 1
            if (x, u, v) not in cache:
                cache[x, u, v] = binary_product(a, b+4*x+4096*u, c+4096*v, n)
            require((cache[x, u, v] >> j) & 1 == 0, (a, b, c, j))
        # Failure probabilities 7/8 and 127/128 including the borrow.
        expected = n - (n * 7 * 127 // (8 * 128)) if c == 0 else n // 128
        require(count == expected, (a, b, c, count, expected))
        forced += count
    print(f"Binary products: {n*len(probes)} rows, {forced} forced zeros.")


def extension_field():
    # In F_8 = F_2[z]/(z^3+z+1), P1 = 1+zt. Use actual repeated
    # multiplication, with no exponent reduction or Frobenius shortcut.
    def times_z(x):
        return (x << 1) ^ (0b1011 if x & 4 else 0)

    powers = [[1] + [0]*15]
    for _ in range(44):
        row = powers[-1]
        powers.append([1] + [row[i] ^ times_z(row[i-1]) for i in range(1, 16)])
    require(powers[:29] == powers[16:], "period of projected powers")
    checked = 0
    for a in range(16):
        for b in range(32):
            for j in range(16):
                if (b//4 + j) % 4 == 0 and (j-a) % 16 >= 8:
                    value = powers[b+4*(j % 4)][j-a] if j >= a else 0
                    require(value == 0, (a, b, j, value))
                    checked += 1
    print(f"Extension field: {checked} forced zeros over F_8.")


def weights():
    n = 12
    rows = [binary_product(0, 4*(j % 4), 0, n) for j in range(n)]

    def transform(x):
        y = 0
        for j in range(n):
            k = x
            coefficient = 0
            while k:
                bit = k & -k
                degree = j - (bit.bit_length()-1)
                if degree >= 0:
                    coefficient ^= (rows[j] >> degree) & 1
                k -= bit
            y |= coefficient << j
        return y

    images = [transform(x) for x in range(1 << n)]
    require(len(set(images)) == (1 << n), "triangular permutation")
    histogram = Counter(y.bit_count() for y in images)
    require(histogram == {j: comb(n, j) for j in range(n+1)}, histogram)
    shifts = {binary_product(a, b, 0, n) for a in range(n) for b in range(16)}
    for h in shifts:
        count = images[h].bit_count()
        law = Counter(y.bit_count()-images[x ^ h].bit_count()
                      for x, y in enumerate(images))
        expected = {2*j-count: comb(count, j) << (n-count) for j in range(count+1)}
        require(law == expected, (h, law))
    print(f"Weight and increment laws: {len(images)} inputs, {len(shifts)} shifts.")


if __name__ == "__main__":
    two_blocks()
    extension_field()
    weights()
