"""Finite cross-checks for the endpoint count theorem. Run with Python 3.10+."""

from collections import Counter
from functools import cache
from itertools import product


def require(ok, *context):
    if not ok:
        raise ValueError(context)


@cache
def radical(n, r):
    """Return c, t with n^(1/r) = c t^(1/r), extracting all rth powers."""
    if n == 0:
        return 0, 1
    c, divisor = 1, 2
    while divisor**r <= n:
        while n % (divisor**r) == 0:
            c *= divisor
            n //= divisor**r
        divisor += 1
    return c, n


@cache
def root_interval(n, r):
    """Outward integer bounds in units of 2^(-56)."""
    value = n << (56 * r)
    low, high = 0, 1 << ((value.bit_length() + r - 1) // r)
    while high - low > 1:
        mid = (low + high) // 2
        if mid**r <= value:
            low = mid
        else:
            high = mid
    return low, low if low**r == value else high


@cache
def check(s, h, sizes, r, k):
    # Multiply (2) by r. Combine equal radicals before enclosing the rest.
    terms = Counter()

    def add(c, b):
        factor, radicand = radical(b, r)
        terms[radicand] += c * factor

    d = k - r
    a = min(d, r)
    add(r, s**k)
    add(d, h**a * s**(k - a))
    previous = 0
    for i, size in enumerate(sizes):
        add(-k * (size - previous), (h - i) ** d)
        previous = size
    lower = sum(c * root_interval(b, r)[c < 0] for b, c in terms.items())
    require(lower >= 0, s, h, sizes, r, k, terms)


def cyclic(n):
    """All subset sums in the cyclic group of the given order."""
    full = (1 << n) - 1
    subsets = range(1, full + 1)
    members = [[i for i in range(n) if x >> i & 1] for x in range(full + 1)]
    translates = [[((x << i) | (x >> (n - i))) & full for i in range(n)]
                  for x in range(full + 1)]
    sums = []
    for x in range(full + 1):
        row = [0]
        for y in subsets:
            bit = y & -y
            row.append(row[y - bit] | translates[x][bit.bit_length() - 1])
        sums.append(row)

    checks, equalities, cases = 0, 0, 0
    for p in subsets:
        h = p.bit_count()
        stabilizer = sum(1 << i for i in range(n) if translates[p][i] == p)
        for b in subsets:
            s, final = sums[p][b].bit_count(), sums[b][b].bit_count()
            equality = 2 * h * final == s * (s + h)
            cosets = {translates[stabilizer][i] for i in members[b]}
            parts = [c & b for c in cosets]
            pair_sums = [sums[x][y] for i, x in enumerate(parts) for y in parts[i:]]
            classified = (stabilizer.bit_count() == h
                          and len(set(pair_sums)) == len(pair_sums)
                          and all(z.bit_count() == h for z in pair_sums))
            require(equality == classified, n, p, b, equality, classified)
            cases += 1
            equalities += equality
    # Independent of any choice of minimizers in the proof.
    for b in subsets:
        power = [1]
        for _ in range(5):
            power.append(sums[power[-1]][b])
        for k in range(2, 6):
            for r in range(1, k):
                for f in range(full + 1) if n <= 5 else [0]:
                    forbidden = sums[f][power[k - r]]
                    counts = [(t & ~forbidden).bit_count()
                              for t in translates[power[k]]]
                    for p in subsets:
                        s = (sums[p][power[r]] & ~f).bit_count()
                        sizes = tuple(sorted(counts[x] for x in members[p]))
                        check(s, p.bit_count(), sizes, r, k)
                        checks += 1
    return checks, cases, equalities


def two_rows(n):
    """All nonempty starts, increments through the origin, actual box ends."""
    points = list(product(range(n), range(2)))
    box = set(points)

    def subset(mask):
        return {x for i, x in enumerate(points) if mask >> i & 1}

    checks = 0
    for b in range(1, 1 << (2 * n), 2):
        increments = subset(b)
        power = [{(0, 0)}]
        for _ in range(4):
            power.append({(x + u, y + v) for x, y in power[-1]
                          for u, v in increments} & box)
        reach = [{(x, y): {(x + u, y + v) for u, v in t} & box
                  for x, y in points} for t in power]
        for mask in range(1, 1 << (2 * n)):
            starts = subset(mask)
            for k in range(2, 5):
                sizes = tuple(sorted(len(reach[k][x]) for x in starts))
                for r in range(1, k):
                    s = len(set().union(*(reach[r][x] for x in starts)))
                    check(s, len(starts), sizes, r, k)
                    checks += 1
    return checks


def main():
    counts = [cyclic(n) for n in range(1, 8)]
    checked, total, equal = map(sum, zip(*counts))
    print("cyclic distribution checks", checked)
    print("cyclic equality checks", total, "equalities", equal)
    print("two-row distribution checks", sum(two_rows(n) for n in range(1, 5)))


if __name__ == "__main__":
    main()
