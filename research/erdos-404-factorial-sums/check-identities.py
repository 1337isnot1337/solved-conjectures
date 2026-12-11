"""Small exact cross-checks for the written arguments in Erdős 404.

Run with Python 3.12 or later. These are diagnostics, never hypotheses.
"""

from collections import Counter, defaultdict
from itertools import combinations, permutations
from math import comb, prod


def require(condition, context):
    if not condition:
        raise ArithmeticError(context)


def det(rows):
    size = len(rows)
    return sum(
        (-1) ** sum(a > b for a, b in combinations(s, 2))
        * prod(row[col] for row, col in zip(rows, s))
        for s in permutations(range(size))
    )


def moments(ys):
    # Successive multiplication by X in the rising factorial basis.
    weights = [1]
    out = []
    for _ in ys:
        out.append(sum(c * y for c, y in zip(weights, ys)))
        weights = [0] + weights
        for j in range(len(weights) - 1):
            weights[j] -= j * weights[j + 1]
    return out


def hankel_tests():
    minors = shifts = 0
    for d in range(1, 4):
        for q in (8, 9, 15, 25, 29, 49, 61):
            for a in range(-4, 16):
                ys = [q // 3]
                for i in range(3 * d + 1):
                    ys.append(((a + i) * ys[-1] + q // 2) % q - q // 2)
                m, n = moments(ys[:-1]), moments(ys[1:])
                for k, y in enumerate(n):
                    require((y - ys[1] * (a + 1) ** k) % q == 0, (d, a, q, k))
                    if k < len(m) - 1:
                        shifted = sum(comb(k, i) * m[i + 1] for i in range(k + 1))
                        require(shifted == y, (d, q, a, k))
                        shifts += 1
                for rows in combinations(range(2 * d + 1), d + 1):
                    minor = det([m[i : i + d + 1] for i in rows])
                    require(minor % (q**d) == 0, (d, q, a, rows))
                    minors += 1

    # Non-degenerate pairings supported at distinct integer nodes.
    # A zero node gives an intentional drop in rank under the shift.
    growth = drops = 0
    for r in range(1, 5):
        for nodes in combinations(range(-4, 5), r):
            m = [sum((j + 1) * x**i for j, x in enumerate(nodes)) for i in range(2 * r)]
            old = det([m[i : i + r] for i in range(r)])
            n = [sum((j + 1) * x * (x + 1) ** i for j, x in enumerate(nodes))
                 for i in range(2 * r - 1)]
            new = det([n[i : i + r] for i in range(r)])
            require(old and new == prod(nodes) * old, nodes)
            growth += int(new != 0)
            drops += int(new == 0)
    print(f"{minors} minors, {shifts} moment shifts, {growth} growth identities, {drops} rank drops")


def valuation(x, p):
    t = 0
    while x % p == 0:
        x //= p
        t += 1
    return t


def words(z, p, rows, q):
    # A deliberately sparse three-word law keeps the levels nontrivial.
    # Per row choose the empty word, its first term or its second term.
    data = [(0, 0)]
    base, slope = 1, 0
    for j in range(rows * p):
        if j % p == 0:
            h = z + j + 1
            choices = ((0, 0), (base, slope), (base * h, slope * h + base))
            data = [((x + a) % q, (y + b) % q) for x, y in data for a, b in choices]
        t = z + j + 1
        base, slope = (base * t) % q, (slope * t + base) % q
    return data


def collisions(data, value_mod, slope_mod):
    classes = Counter((x % value_mod, y % slope_mod) for x, y in data)
    return sum(n * n for n in classes.values())


def fourier(data, q, p, slope_mod=1):
    # Unnormalized sum over primitive frequencies, by subtracting
    # orthogonality at the two consecutive precisions.
    return (q * collisions(data, q, slope_mod)
            - (q // p) * collisions(data, q // p, slope_mod))


def tail_tests():
    samples = orbits = strict = modified = 0
    for p, k, bound in ((5, 4, 1), (7, 4, 1), (3, 6, 2), (5, 5, 2)):
        q, r = p**k, k // 2
        totals = defaultdict(lambda: [0, 0, 0])
        for z in range(0, q, p):
            jumps = [valuation(z + i * p, p) for i in range(1, k + 1)]
            if max(jumps) > bound:
                continue
            j = next(i for i in range(1, k + 1) if sum(jumps[:i]) >= r + bound)
            level = sum(jumps[:j])
            if level >= k:
                continue
            # The algebraic step of (2) needs r + bound <= level < k
            # and k - r > bound. The larger cutoff is for the iteration.
            require(k - r > bound, (p, k, bound))
            m = k - level
            entire = words(z, p, k, q)
            prefix = words(z, p, j, q)
            tail = words(z + j * p, p, m, p**m)
            direct = fourier(entire, q, p)
            filtered = fourier(entire, q, p, p**r)
            pairs = collisions(prefix, p**level, p**r)
            # All counts use 3^(2k) equally weighted pairs. Unused rows
            # in the shortened tail contribute the last power of 3.
            rhs = p**level * pairs * fourier(tail, p**m, p) * 9 ** (k - j - m)
            require(0 <= filtered <= rhs, (p, k, z, filtered, rhs))
            key = (j, level, z % p ** (k - r))
            group = totals[key]
            group[0] += direct
            group[1] += filtered
            group[2] += rhs
            modified += int(filtered != direct)
            samples += 1
        require(totals, (p, k))
        for key, (a, b, c) in totals.items():
            require(a == b <= c, (p, k, key, a, b, c))
            strict += int(a < c)
        orbits += len(totals)
    require(modified and strict, "degenerate test")
    print(f"{samples} parameters, {orbits} orbits, {strict} strict bounds, {modified} changed integrands")


if __name__ == "__main__":
    hankel_tests()
    tail_tests()
