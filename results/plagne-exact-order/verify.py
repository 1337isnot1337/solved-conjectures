"""Exact finite part of Plagne's Conjecture 28. Only the standard library is used."""

from fractions import Fraction
from itertools import combinations
from math import comb, gcd


def triangle(j):
    return j * (j + 1) // 2


def cuts(h, r, z):
    for e in range(z + 1):
        m = h - r + e
        yield m // 2, m - m // 2, e


def excluded(h, c, r, z, excess, budget):
    """Test the scalar packing inequality with rational arithmetic."""
    if budget < 1 + (c == 3):
        return True
    for p, q, e in cuts(h, r, z):
        w = p * q + triangle(p + q) - triangle(h) - e * p
        if p >= 4 and w >= 0:
            factor = 3 + Fraction(2 * (q - e), p - 3) + Fraction(2 * p, q - 3)
            if w * c + 1 - r + excess > factor * budget:
                return True
    return False


def profiles(h, c, budget):
    """Enumerate b_i with first maximizing index k and slope u/k."""
    cap = [comb(c + i - 1, i) - 1 for i in range(h + 1)]

    def extend(b, left):
        i = len(b)
        if i > h:
            yield b
            return
        low = max(b[-1] + c, max(b[j] + b[i - j] for j in range(1, i)))
        high = min(cap[i], (i * u - (i < k)) // k)
        if i == k:
            low = max(low, u)
        if i != t:
            low = max(low, (i * u - left + k - 1) // k)
        for x in range(low, high + 1):
            cost = 0 if i == t else i * u - k * x
            yield from extend(b + [x], left - cost)

    for k in range(2, h + 1):
        t = triangle(h) % k
        j = 2 if t == 1 else 1
        upper = min(cap[k], k * (budget + cap[j]) // j)
        for u in range(k * c, upper + 1):
            left = k * budget
            if t != 1:
                left -= u - k * (c - 1)
            yield from extend([0, c - 1], left)


def orders(h, c, r, z, excess, b):
    """Return possible group sizes after packing and composition tests."""
    upper = sum(b) + h - excess
    for p, q, e in cuts(h, r, z):
        size = (sum(b[:p + 1]) + sum(b[:q + 1]) + q * b[p] + p * b[q]
                + p + q + 1 - e * (b[p] + 1))
        if size > upper:
            return
    weights = [max(x, i * c) for i, x in enumerate(b)]
    best = [0]
    for s in range(1, triangle(h) + 1):
        best.append(max(best[s - i] + weights[i] for i in range(1, min(s, h) + 1)))
    yield from range(best[-1] + c, upper + 1)


def check_group(n, b):
    """Enumerate normalized sets, then restore every possible translation."""
    c = b[1] + 1
    mask = (1 << n) - 1

    def shift(bits, a):
        return ((bits << a) & mask) | (bits >> (n - a))

    matches = translations = 0
    for d in range(1, n):
        if n % d:
            continue
        others = [x for x in range(1, n) if x != d]
        for rest in combinations(others, c - 2):
            if gcd(d, *rest) != 1:
                continue
            moves = (d,) + rest
            layers = [1]
            for goal in b[1:]:
                nxt = layers[-1]
                for x in moves:
                    nxt |= shift(layers[-1], x)
                if nxt.bit_count() != goal + 1:
                    break
                layers.append(nxt)
            else:
                matches += 1
                for a in range(n):
                    translations += 1
                    union = 0
                    for i in range(1, len(layers)):
                        union |= shift(layers[i], (i * a) % n)
                    if union == mask:
                        raise RuntimeError((n, b, moves, a))
    return matches, translations


def main():
    parameters = passed = cases = matches = translations = 0
    for h in range(7, 48):
        for c in range(3, h):
            for r in range(1, h + 1):
                for z in (0, 1):
                    excess = c * comb(r, 2) + 1 - z
                    budget = h - c - excess
                    if excluded(h, c, r, z, excess, budget):
                        continue
                    parameters += 1
                    for b in profiles(h, c, budget):
                        sizes = list(orders(h, c, r, z, excess, b))
                        if sizes:
                            passed += 1
                            print(f"h={h} c={c} r={r} z={z} n={sizes} b={b[1:]}")
                        for n in sizes:
                            cases += 1
                            count, shifts = check_group(n, b)
                            matches += count
                            translations += shifts
    print(f"{parameters=} {passed=} {cases=} {matches=} {translations=} covers=0")
    if (parameters, passed, cases, matches, translations) != (67, 14, 20, 24, 5998):
        raise RuntimeError("Unexpected enumeration totals")


if __name__ == "__main__":
    main()
