"""Exact supporting checks for the effective tournament criterion. Python 3.10+."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations
from math import factorial


def check(condition, *case):
    if not condition:
        raise ArithmeticError(case)


def test(counts):
    s = n = sum(counts)
    v12 = F(n**3 - sum(a**3 for a in counts), 3) + F(
        n**2 - sum(a**2 for a in counts), 2
    )
    retained = 0
    for a in sorted(counts):
        retained += (a - 1) * (s - a) * s
        s -= a
    return v12 / n**2, retained / v12


def passes(h, q):
    return h * q**2 >= 144 and h * q**6 >= 324 * (1 - q) ** 2


def exp_lower(x):
    return sum(x**i / factorial(i) for i in range(101))


def scalar_checks():
    for m, h in [(2, 5300), (3, 420), (4, 258), (120, 150)]:
        check(passes(h, (1 - F(1, m)) * (1 - F(1, 2 * h))), m, h)
    check(passes(*test([120, 121, 122, 123])))
    check(passes(*test([1] * 10000 + [11] * 10000)))
    check(not passes(*test([1] * 10000 + [10000])))
    # Use pi > 3.14, sqrt(3) < 1.733 and sqrt(2/pi) < 0.8.
    pi = F(314, 100)
    check(3 / (2 * (pi**2 - F(3, 4))) < F(17, 100))
    check((F(49, 100) * 2 * pi) ** 2 / 24 > F(39, 100))
    check(2 * (6 + F(1, 6)) / exp_lower(F(18)) < F(1, 10000))
    check(6**2 * 12 < exp_lower(F(26, 100) * 12) ** 2)
    k = F(11, 189)
    check((1 + k) * (F(32, 100) + k / (F(3, 5) - k)) <= F(3, 5))
    check(F(115, 100) * (F(7, 10) + F(15, 1) / F(9, 2)) <= 6)
    tail_sq = F(75**6 * 144**9 * 2**15, 12**3) / exp_lower(F(2925, 10000) * 144) ** 2
    check(tail_sq < F(5, 1000) ** 2)
    a = F(1733, 18000)
    b = F(7, 8 * 18 * 12) + F(19, 7200)
    check(3 * a + F(32, 5) * b + F(7, 1000) < F(35, 100))
    check(F(32, 5) * a + 15 * b + F(7, 1000) < F(73, 100))
    check(F(2, 5) * (1 - F(8, 100)) > F(35, 100))
    check(F(84, 100) * (1 - F(8, 100)) > F(73, 100))
    check((F(6, 10) - F(145, 1000)) ** 2 > F(4, 10) ** 2 * (1 + F(5, 144)))


def words(counts):
    if not any(counts):
        yield ()
    for i, a in enumerate(counts):
        if a:
            counts[i] -= 1
            for tail in words(counts):
                yield (i,) + tail
            counts[i] += 1


def scores(counts):
    # Compute each orientation's contribution in the actual two-letter word.
    for word in words(list(counts)):
        values = []
        for i, j in combinations(range(len(counts)), 2):
            w = [k for k in word if k == i or k == j]
            vals = [0, 0]
            for h, (x, y) in enumerate(zip(w, w[1:]), 1):
                if x != y:
                    vals[int(y == i)] += h
            values.append(vals)
        yield tuple(dict.fromkeys(reversed(word))), values


def check_prefixes(counts):
    letters = tuple(range(len(counts)))
    orders = list(permutations(letters))
    pairs = list(combinations(letters, 2))
    records = list(scores(counts))
    h, q = test(counts)
    n = sum(counts)
    v12 = n * n * h
    retained = []
    for order in orders:
        s = n
        total = 0
        for i in order:
            a = counts[i]
            total += (a - 1) * (s - a) * s
            s -= a
        retained.append(total)
    check(min(retained) == q * v12)
    seen = 0
    for bits in range(1 << len(pairs)):
        orient = [(bits >> j) & 1 for j in range(len(pairs))]
        edges = {(i, j) if f else (j, i) for (i, j), f in zip(pairs, orient)}
        moments = defaultdict(lambda: [0, 0, 0])
        for order, values in records:
            score = sum(v[f] for v, f in zip(values, orient))
            rec = moments[order]
            rec[0] += 1
            rec[1] += score
            rec[2] += score**2
        for size in reversed(range(len(letters))):
            for pref in permutations(letters, size):
                for i in letters:
                    if i not in pref:
                        for j, value in enumerate(moments[pref + (i,)]):
                            moments[pref][j] += value
        for pref, (mass, first, second) in moments.items():
            left = set(letters)
            mu2 = sum(counts[i] * counts[j] for i, j in pairs)
            base = v12
            for i in pref:
                s = sum(counts[j] for j in left)
                base -= s**2 - counts[i] ** 2
                left.remove(i)
                mu2 += sum(counts[j] if (i, j) in edges else -counts[j] for j in left)
            for i, j, k in combinations(left, 3):
                if ((i, j) in edges) == ((j, k) in edges) == ((k, i) in edges):
                    a, b, c = (counts[x] for x in (i, j, k))
                    base -= F(24 * a * b * c, a + b + c)
            check(2 * first == mass * mu2, counts, bits, pref)
            check(12 * (second * mass - first**2) == base * mass**2, counts, bits, pref)
            check(q * v12 <= base <= v12)
            seen += 1
    return 1 << len(pairs), len(records) << len(pairs), seen


def shifted_peak():
    flags = tuple(map(int, "111101101111111"))
    dist = Counter(sum(v[f] for v, f in zip(values, flags))
                   for _, values in scores([1, 1, 1, 1, 1, 4]))
    check(sum(dist.values()) == 15120)
    check(sum((k - 15) * cnt for k, cnt in dist.items()) == 0)
    check([dist[k] for k in range(14, 18)] == [1434, 1513, 1519, 1431])
    check(all(dist[k] < dist[16] for k in dist if k != 16))


if __name__ == "__main__":
    scalar_checks()
    shifted_peak()
    runs = [check_prefixes(a) for r in range(2, 5)
            for a in combinations_with_replacement(range(1, 7), r) if sum(a) <= 7]
    orient, words_checked, prefixes = map(sum, zip(*runs))
    print(f"{len(runs)} profiles, {orient} orientations, {words_checked} words, "
          f"{prefixes} conditional laws. Constants and shifted peak passed.")
