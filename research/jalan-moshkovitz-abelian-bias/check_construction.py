"""Exact checks for the cyclic tests, mixed radices, quotient and encoder estimates."""

from collections import Counter
from functools import cache
from itertools import product
from math import gcd, isqrt, lcm, prod


def require(ok, evidence):
    if not ok:
        raise ArithmeticError(evidence)


def clog(n):
    return (n - 1).bit_length()


def magnitude(a, m):
    return min(a % m, -a % m)


def nearest(a, m):
    return (2 * a + m) // (2 * m)


def vectors(moduli):
    return product(*(range(m) for m in moduli))


@cache
def fractions(p):
    # Count successes with exact dyadic weights, retaining the first maximizer.
    good = {
        a: [j for j in range(1, p) if 8 * magnitude(a * j, p) >= 3 * p]
        for a in range(-(p // 2), p // 2 + 1) if a
    }
    n = 32 * clog(p)
    weights = [1 << n] * p
    out = []
    for _ in range(n):
        a = max(good, key=lambda z: sum(weights[j] for j in good[z]))
        out.append((a, p))
        for j in good[a]:
            weights[j] //= 2
    require(max(weights[1:]) <= 1 << (n - n // 32), p)
    return out


@cache
def tests(Q):
    size = 1 << (4 * clog(Q))
    p, acc = 5, 1
    out = []
    while acc < size:
        if all(p % d for d in range(2, isqrt(p) + 1)):
            out += fractions(p)
            acc *= p
        p += 2
    return Counter(out)


def scalar_checks():
    n = 0
    for d in range(1, 13):
        Q = 1 << d
        c = tests(Q)
        for k in range(1, Q // 2 + 1):
            hits = sum(w for (a, p), w in c.items()
                       if 8 * magnitude(a * k, p) >= 3 * p)
            require(64 * hits >= c.total(), (Q, k))
            n += 1
    # Test both signs of rounding through every rational on several grids.
    grid = 0
    for inv in (32, 64, 97, 128, 255):
        q = 2 * inv
        shifts = Counter()
        for (a, p), count in tests(q).items():
            shifts[nearest(q * a, p)] += count
        shifts[1] += shifts.total()
        for m in (97, 128, 257, 500, 1023):
            for k in range(1, m):
                if inv * magnitude(k, m) < m:
                    continue
                hits = sum(w for s, w in shifts.items()
                           if 16 * magnitude(k * s, m) >= m)
                require(hits * 128 >= shifts.total(), (inv, k, m))
                grid += 1
    print("Positive integer frequencies:", n, "integer test phases:", grid)


def mixed_checks():
    checks = negative = unreduced = 0
    for moduli in ((5, 7), (8, 8), (17, 19), (3, 7, 11),
                   (8, 8, 8, 8), (4, 9, 16), (11, 13, 17), (40, 40)):
        order = prod(moduli)
        scale = lcm(*moduli)
        w = [prod(moduli[:i]) for i in range(len(moduli))]
        c = tests(2 * order)
        samples = []
        for (a, p), weight in c.items():
            point = [nearest(m * b * a, p) % m for m, b in zip(moduli, w)]
            samples.append((a, p, weight, point))
        for x in vectors(moduli):
            if not any(x):
                continue
            k = [u if 2 * u <= m else u - m for u, m in zip(x, moduli)]
            K = sum(a * b for a, b in zip(k, w))
            require(0 < abs(K) < order, (moduli, x, K))
            kscaled = [u * (scale // m) for u, m in zip(k, moduli)]
            total = sum(map(abs, kscaled))
            if total * 4 > scale:
                unreduced += 2 * abs(K) > order
                continue
            hits = 0
            for a, p, weight, point in samples:
                phase = sum(t * u for t, u in zip(point, kscaled))
                err = magnitude(p * phase - a * K * scale, p * scale)
                require(2 * err <= p * total, (x, a, p, err))
                if 8 * magnitude(a * K, p) >= 3 * p:
                    require(4 * magnitude(phase, scale) >= scale, (x, a, p))
                    hits += weight
            require(64 * hits >= c.total(), (moduli, x))
            checks += 1
            negative += K < 0
    require(negative and unreduced, (negative, unreduced))
    print("Small-total character tuples:", checks, "negative integers:", negative,
          "large-total tuples past half the order:", unreduced)


def coordinate_checks():
    # All ordered pairs in this range, including common divisors and coprime cases.
    count = 0
    for a, b in product(range(2, 27), repeat=2):
        g = gcd(a, b)
        u, v = a // g, b // g
        r = pow(u, -1, v)
        s = (1 - r * u) // v
        points = {((r * u * x + y) % a, (-s * v * x + y) % b)
                  for x, y in vectors((g, lcm(a, b)))}
        require(len(points) == a * b, (a, b))
        count += len(points)
    print("Coordinate pairs mapped bijectively:", count)


def packing_checks():
    n = 0
    for base in (2, 3, 5, 6):
        for counts in product((0, 1, 2, 19, 51), repeat=4):
            mods = [base ** j for j, count in enumerate(counts, 1)
                    for _ in range(count)]
            if not mods:
                continue
            L = clog(prod(mods))
            b = clog(2 * L)
            m = (L + b - 1) // b
            small = [a for a in mods if a <= L]
            if not small:
                continue
            buckets = {}
            for a in small:
                buckets.setdefault(1 << clog(clog(a)), []).append(a)
            factors = []
            for group in buckets.values():
                copies = (len(group) + m - 1) // m
                require(len(group) <= copies * m, counts)
                require(all(group[-1] % a == 0 for a in group), group)
                factors.extend([group[-1]] * copies)
            require(clog(prod(factors)) <= 8 * b, (mods, factors))
            n += 1
    print("Invariant-factor packings:", n)


def local_estimate():
    # Lines over a prime field have at most one intersection per pair.
    # Use 1024 points on each line. For at most eight lines the loss is <= 1/256.
    p, d, D, M = 1031, 1024, 1031, 10**8
    n = 0
    for s in range(1, 9):
        for k in range(1, s + 1):
            for seed in (1, 17, 58):
                z = {}
                for j in range(s):
                    val = 100000 if j < k else 52
                    val *= (-1) ** (j + seed)
                    for x in range(d):
                        y = (j * x + j * j * seed) % p
                        z[x, y] = z.get((x, y), 0) + val
                require(256 * len(z) >= 255 * d * s, (s, k))
                # An adversarial sum of all smaller terms with magnitude < 48.
                hits = sum((magnitude(v, M) - 47 * D) * 2 * D >= 100000
                           for v in z.values())
                require(256 * hits >= d * (256 * k - 2 * s), (s, k, seed))
                n += 1
    print("Local expansion and threshold cases:", n)


if __name__ == "__main__":
    scalar_checks()
    mixed_checks()
    coordinate_checks()
    packing_checks()
    local_estimate()
