"""Generate the integer set and test the constructions in deterministic.md and vector.md."""

from collections import Counter
from functools import cache
from math import isqrt


def require(condition, data):
    if not condition:
        raise ArithmeticError(data)


@cache
def prime_list(p):
    # Maximize the current weight of successful rows, using exact dyadics.
    total = 32 * (p-1).bit_length()
    successes = {t: [u for u in range(1, p) if 3*p <= 8*((t*u) % p) <= 5*p]
                 for t in range(1, p)}
    weights = [1 << total] * p
    result = []
    for _ in range(total):
        t = max(successes, key=lambda s: sum(weights[u] for u in successes[s]))
        result.append(t)
        for u in successes[t]:
            weights[u] //= 2
    require(max(weights[1:]) <= 1 << (total - total//32), p)
    return result


@cache
def residues(d):
    modulus = 1 << d
    product = 1
    p = 5
    shifts = Counter()
    while product < 1 << (4*d):
        if all(p % k for k in range(2, isqrt(p)+1)):
            product *= p
            for t in prime_list(p):
                shifts[((2*modulus*t + p)//(2*p)) % modulus] += 1
        p += 2
    return shifts


def marks(bits, depth):
    """Each distinct marked interval ending at or before bits."""
    intervals = set()
    for h in range(bits.bit_length()):
        size = 1 << h
        intervals.add((0, size))
        length = size
        for j in range(depth):
            count = 1 << (h//depth + (j < h % depth))
            for start in range(size, 2*size, length):
                for i in range(1, count+1):
                    end = start + i*(length//count)
                    if end <= bits:
                        intervals.add((start, end))
            length //= count
    return intervals


def component(limit, depth):
    """The exact initial segment through limit, for limit >= 1 and depth >= 1."""
    bits = limit.bit_length() - 1
    result = {0} | {1 << i for i in range(bits+1)}
    for a, b in marks(bits, depth):
        for s in residues(b-a):
            x = (1 << b) + (s << a)
            if x <= limit:
                result.add(x)
    return sorted(result)


def binary_vectors(d):
    # Specialized to dimensions 1..12. Use a polynomial basis over F_2.
    s = next(s for s in (1, 2, 3) if (1 << s) >= 2*((d+s-1)//s))
    q = 1 << s
    polynomial = {1: 0b11, 2: 0b111, 3: 0b1011}[s]

    def multiply(x, y):
        z = 0
        while y:
            if y & 1:
                z ^= x
            y >>= 1
            x <<= 1
            if x & q:
                x ^= polynomial
        return z

    forms = []
    weights = [1 << (8*s)] * q
    for _ in range(8*s):
        b = max(range(q), key=lambda v: sum(weights[w] for w in range(q)
                                            if (w & v).bit_count() % 2))
        forms.append(b)
        for w in range(1, q):
            if (w & b).bit_count() % 2:
                weights[w] //= 2
    vectors = Counter()
    for a in range(q):
        values = []
        power = 1
        while len(values) < d:
            values.extend(multiply(power, 1 << j) for j in range(s))
            power = multiply(power, a)
        for b in forms:
            v = sum(1 << j for j in range(d) if (b & values[j]).bit_count() % 2)
            vectors[v] += 1
    return vectors


def check_vectors():
    tested = 0
    for d in range(1, 13):
        lst = binary_vectors(d)
        for c in range(1, 1 << d):
            hit = sum(m for v, m in lst.items() if (c & v).bit_count() % 2)
            require(16*hit >= lst.total(), (d, c))
            tested += 1
    print(f"Binary vector lists: {tested} nonzero forms through dimension 12.")


def check_lists():
    characters = 0
    for d in range(1, 13):
        q = 1 << d
        lst = residues(d)
        for k in range(1, q):
            away = sum(w for t, w in lst.items() if q <= 8*((t*k) % q) <= 7*q)
            require(64*away >= lst.total(), (d, k))
            characters += 1
    print(f"Rounded lists: {characters} nontrivial characters through modulus 4096.")


def check_marks():
    # Compute the minimum number of pieces by dynamic programming, independently
    # of the path used in the proof. Also check the cost without logarithms.
    bits = 2048
    for r in range(1, 9):
        intervals = marks(bits, r)
        lengths = [0] * bits.bit_length()
        cost = [0] + [bits+1] * bits
        for a, b in sorted(intervals):
            cost[b] = min(cost[b], cost[a]+1)
            h = (a or b).bit_length()-1
            lengths[h] += b-a
        require(max(cost) <= r+1, (r, max(cost)))
        for h, length in enumerate(lengths):
            m = 1 << h
            require(length**r <= ((1+2*r)*m)**r * m, (r, h, length))
    print(f"Marked covers and total lengths: 8 depths, {bits} endpoints each.")


def check_initial_intervals():
    # Test the stronger finite statement using the least prefix density through N.
    tested = 0
    for r in (1, 2, 3):
        large = component(1000, r)
        for n in range(1, 14):
            shifts = component(n, r)
            require(shifts == [x for x in large if x <= n], (r, n))
            for mask in range(1 << n):
                num, den = 1, 1
                for j in range(1, n+1):
                    count = (mask & ((1 << j)-1)).bit_count()
                    if count*den < j*num:
                        num, den = count, j
                union = 0
                for shift in shifts:
                    union |= mask << shift
                size = (union & ((1 << n)-1)).bit_count()
                gain = n*num*(den-num)
                require((size*den - n*num)*den*1024*(r+2) >= gain, (r, n, mask))
                best = max(((mask | (mask << shift)) & ((1 << n)-1)).bit_count()
                           for shift in shifts if shift)
                require((best*den - n*num)*den*3072*(r+2) >= gain, (r, n, mask, best))
                tested += 1
    print(f"Integer density inequality: {tested} initial segments.")


if __name__ == "__main__":
    check_lists()
    check_vectors()
    check_marks()
    check_initial_intervals()
