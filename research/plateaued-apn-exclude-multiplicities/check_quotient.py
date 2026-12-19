"""Direct triple counts for the quotient estimates. Run with Python 3.12+."""
from collections import Counter
from itertools import combinations


def require(condition, witness):
    if not condition:
        raise ArithmeticError(witness)


def tables(n):
    size = 1 << n
    modulus = {4: 0x13, 6: 0x43, 8: 0x11B, 10: 0x409}[n]

    def multiply(x, y):
        z = 0
        while y:
            if y & 1:
                z ^= x
            x <<= 1
            if x & size:
                x ^= modulus
            y >>= 1
        return z

    def switch(x):
        u = x
        for _ in range(3):
            u = multiply(u, u)
        u = multiply(u, x)
        trace = 0
        for _ in range(n):
            trace ^= u
            u = multiply(u, u)
        require(trace in (0, 1), (n, x, trace))
        return trace

    cube = [multiply(x, multiply(x, x)) for x in range(size)]
    changed = [y ^ switch(x) ^ (x & 1) for x, y in enumerate(cube)]
    return cube, changed


def direct(f):
    """Check degree, APN, then count each unordered triple at input zero once."""
    size = len(f)
    require(f[0] == 0, size)
    coeff = f.copy()
    for i in range(size.bit_length() - 1):
        mask = 1 << i
        for x in range(size):
            if x & mask:
                coeff[x] ^= coeff[x ^ mask]
    require(all(x.bit_count() <= 2 or c == 0 for x, c in enumerate(coeff)), size)
    for a in range(1, size):
        require(len({y ^ f[x ^ a] for x, y in enumerate(f)}) == size // 2,
                (size, a))
    return Counter(f[x] ^ f[y] ^ f[x ^ y]
                   for x, y in combinations(range(1, size), 2) if y < (x ^ y))


def quotient(f, d, t):
    """Factor out the low d bits, then the image of the offset t."""
    u = t >> d
    size = (len(f) >> d) // (1 if not u else 2)
    bins = Counter(min(y >> d, (y >> d) ^ u) for y in f)
    return bins, size


def run(m):
    n, q = 2 * m, 1 << m
    size, sign = q * q, (-1) ** m
    g, f = tables(n)
    gold, observed = direct(g), direct(f)
    require(Counter(g)[0] == 1 and set(Counter(g).values()) == {1, 3}, n)
    require(gold[0] == observed[0] == 0, n)
    checks = residue_checks = noisy_checks = 0
    for d in range(m):
        for t in range(1, size):
            ng, b = quotient(g, d, t)
            nf, _ = quotient(f, d, t)
            a = size // b
            witness = (n, d, t)
            error = sum((nf[y] - ng[y]) ** 2 for y in nf.keys() | ng.keys())
            noisy_checks += (error > 0)
            # The transform at zero is T. At a nonzero z it is 2*mu[z]-T.
            total = (size - 1) // 3
            subspace = set(range(1 << d)) | {t ^ x for x in range(1 << d)}
            mass = total + sum(2 * gold[z] - total for z in subspace if z)
            require(len(subspace) == a and mass % a == 0, witness)
            require(a * observed[t] >= mass - error, (witness, mass, error))
            checks += 1
            if d:
                require(ng == nf, witness)
            if any(k % 3 != (y == 0) for y, k in nf.items()) or not nf[0]:
                continue
            residue_checks += 1
            eta = (-1) ** (a.bit_length() - 1)
            mu = observed[t]
            require(3 * a * mu >= size - a - sign * q * (nf[0] - a), witness)
            require(9 * a * mu >= 2 * (b - 1) - eta * sign * q - a, witness)
            require(9 * a * mu >= 2 * (b - 1) - eta * q - a, witness)
            # Test the unrelaxed Parseval bound as well, clearing q^2.
            l2 = sum((q * (v - a) + sign * (a - size * (y == 0))) ** 2
                     for y, v in nf.items()) + (b - len(nf)) * (q * a - sign * a) ** 2
            require(9 * a * size * mu >= l2, witness)
            if d and d <= m - 3:
                require(3 * mu >= 2 * q - 1, witness)
    print(f"n={n}  min={min(observed[t] for t in range(1, size))}  "
          f"stability={checks}  positive_error={noisy_checks}  residue={residue_checks}")


if __name__ == "__main__":
    for half_dimension in range(2, 6):
        run(half_dimension)
