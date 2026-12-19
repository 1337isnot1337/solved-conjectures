"""Auxiliary exact identity checks for eventual.md. Run with Python 3.10+."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations
from math import factorial, isqrt
from random import Random


def require(ok, context):
    if not ok:
        raise ArithmeticError(context)


def times(f, g, shift=0):
    result = Counter()
    for i, x in f.items():
        for j, y in g.items():
            result[shift + i + j] += x * y
    return result


@cache
def rectangle(m, n):
    return Counter(map(sum, combinations_with_replacement(range(n + 1), m)))


def moments(f):
    total = sum(f.values())
    mean = Fraction(sum(i * x for i, x in f.items()), total)
    var = sum((i - mean) ** 2 * x for i, x in f.items()) / total
    return mean, var


def direct(vertices, a, wins):
    # Literal two-letter subwords, with one visit per distinct word.
    pairs = list(combinations(vertices, 2))
    left = list(a)
    word = []
    out = Counter()

    def visit(remaining):
        if not remaining:
            score = 0
            for u, v in pairs:
                w = [i for i in word if i == u or i == v]
                score += sum(k for k, edge in enumerate(zip(w[1:], w), 1)
                             if edge in wins)
            out[score] += 1
            return
        for i in vertices:
            if left[i]:
                left[i] -= 1
                word.append(i)
                visit(remaining - 1)
                word.pop()
                left[i] += 1

    visit(sum(a[i] for i in vertices))
    return out


def replay(a, mask):
    vertices = tuple(range(len(a)))
    wins = {(i, j) if mask >> bit & 1 else (j, i)
            for bit, (i, j) in enumerate(combinations(vertices, 2))}
    n = sum(a)
    exact = direct(vertices, a, wins)
    mean, var = moments(exact)
    require(2 * mean == sum(a[i] * a[j] for i, j in combinations(vertices, 2)), a)

    @cache
    def end(rest):
        return direct(rest, a, wins)

    def test(prefix):
        shift = 0
        f = Counter({0: 1})
        rest = list(vertices)
        for i in prefix:
            rest.remove(i)
            shift += sum(a[j] for j in rest if (i, j) in wins)
            f = times(f, rectangle(a[i] - 1, sum(a[j] for j in rest)))
        return times(f, end(tuple(rest)), shift)

    # All one-step terms. Check the cyclic variance correction independently.
    first = Counter()
    for i in vertices:
        term = test((i,))
        first.update(term)
        m, v = moments(term)
        b = n - a[i]
        require(m - mean == sum(a[j] for j in vertices if (i, j) in wins)
                - Fraction(b, 2), (a, mask, i))
        sub = end(tuple(j for j in vertices if j != i))
        correction = sum(Fraction(2 * a[i] * a[j] * a[k], a[i] + a[j] + a[k])
                         for j, k in permutations(vertices, 2)
                         if (i, j) in wins and (j, k) in wins and (k, i) in wins)
        require(var - moments(sub)[1] == Fraction(a[i] * b * (n + 1), 12)
                - correction, (a, mask, i))
        require(v <= var + Fraction(n ** 2, 2), (a, mask, i))
    require(exact == first, (a, mask))

    # Group four successive deletions. In a singleton pair take the order
    # giving zero mutual contribution, then multiply by 1 + q.
    combined = Counter()
    groups = 0
    for prefix in permutations(vertices, 4):
        pairs = [(i, j) for i, j in (prefix[:2], prefix[2:])
                 if a[i] == a[j] == 1]
        if any(pair in wins for pair in pairs):
            continue
        term = test(prefix)
        for _ in pairs:
            term = times(term, rectangle(1, 1))
        m, v = moments(term)
        require(abs(m - mean) <= 2 * n, (a, mask, prefix))
        require(v <= var + n * n + Fraction(len(pairs), 4), (a, mask, prefix))
        combined.update(term)
        groups += 1
    require(combined == exact, (a, mask))
    return sum(exact.values()), groups


def check_cycles():
    tests = 0
    for m in range(1, 7):
        for n in range(m, 10):
            enumerator = Counter()
            for perm in permutations(range(m)):
                unused = set(range(m))
                f = Counter({0: 1})
                while unused:
                    i = min(unused)
                    d = 0
                    while i in unused:
                        unused.remove(i)
                        d += 1
                        i = perm[i]
                    f = times(f, Counter({d * t: 1 for t in range(n + 1)}))
                enumerator.update(f)
            g = rectangle(m, n)
            require(enumerator == Counter({k: factorial(m) * x for k, x in g.items()}),
                    (m, n))
            require(moments(g) == (Fraction(m * n, 2), Fraction(m * n * (m + n + 1), 12)),
                    (m, n))
            tests += 1
    return tests


def weight_squared(pair):
    m, n = pair
    return m * n * (m + n + 1)


@cache
def radicands(H):
    """L as a sum of square roots of positive integers."""
    if not H:
        return ()
    total = sum(map(weight_squared, H))
    for i, pair in enumerate(H):
        w2 = weight_squared(pair)
        if pair[0] == 1 and w2 > 16 * (total - w2):
            return (w2,) + radicands(H[:i] + H[i + 1:])
    return (total,)


def compare(lhs, rhs):
    if sorted(lhs) == sorted(rhs):
        return
    scale = 10 ** 20
    upper = sum(isqrt(x * scale ** 2) + 1 for x in lhs)
    lower = sum(isqrt(x * scale ** 2) for x in rhs)
    require(upper <= lower, (lhs, rhs))


def check_weights():
    choices = [(1, n) for n in (1, 2, 5, 20, 100, 500, 3000, 20000)]
    choices += [(2, 3), (4, 20), (12, 76)]
    tests = 0
    for size in range(1, 6):
        for H in combinations_with_replacement(choices, size):
            total = sum(map(weight_squared, H))
            L = radicands(H)
            compare((total,), L)
            compare(L, (4 * total,))
            for i, factor in enumerate(H):
                old = H[:i] + H[i + 1:]
                compare(L, (weight_squared(factor),) + radicands(old))
                tests += 1
    return tests


if __name__ == "__main__":
    cases = [(a, i) for a in ((1, 1, 1, 1), (2, 1, 1, 2), (1, 1, 1, 3))
             for i in range(64)]
    rng = Random(1263)
    for a in ((1, 1, 1, 1, 2), (2, 1, 2, 1, 1), (1, 1, 1, 1, 1, 2)):
        for i in rng.sample(range(1 << (len(a) * (len(a) - 1) // 2)), 10):
            cases.append((a, i))
    words, groups = map(sum, zip(*(replay(*case) for case in cases)))
    print(len(cases), "profiles with orientations,", words, "words,", groups, "groups")
    print(check_cycles(), "cycle descriptions")
    print(check_weights(), "one-factor weight comparisons")
