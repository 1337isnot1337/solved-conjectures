"""Verify the word constraints, sign identity, and trace bound on small examples."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import factorial
from random import Random


def require(condition):
    if not condition:
        raise AssertionError("failed cross-check")


def word_assignment(seed, odd):
    # Heisenberg group over F_13, with genuinely noncommuting labels.
    p = 13

    def mul(x, y):
        a, b, c = x
        i, j, k = y
        return ((a+i) % p, (b+j) % p, (c+k+a*j) % p)

    group = list(product(range(p), repeat=3))
    unit = group[0]
    rng = Random(seed)
    rng.shuffle(group)
    words = list(product(range(2), repeat=4))
    # Position zero is the initial register. For each consecutive pair
    # of blocks the edge determines both endpoints. At the final layer
    # the same block can have different labels on different arrivals.
    base = {k: rng.choice(group) for k in product(range(3), range(2), range(2))}
    variables = list(product(range(4), range(2)))
    values = {k: unit for k in variables}
    suffix = [unit] if odd else [unit, (1, 1, 0)]

    def evaluate(w, a):
        z = mul(values[0, w[0]], a)
        for j in range(1, 4):
            other = w[2]
            z = mul(mul(values[j, w[j]], base[j-1, w[j], other]), z)
        return z

    tests = defaultdict(list)
    for u, v in combinations(words, 2):
        j = max(k for k in range(4) if u[k] != v[k])
        for a, b in product(suffix, repeat=2):
            tests[j, 1].append((u, v, a, b, False))
    if odd:
        for u, v in combinations_with_replacement(words, 2):
            tests[3, max(u[3], v[3])].append((u, v, unit, unit, True))

    def passes(x):
        u, v, a, b, inverse = x
        g, h = evaluate(u, a), evaluate(v, b)
        return mul(g, h) != unit if inverse else g != h

    for var in variables:
        for g in group:
            values[var] = g
            if all(passes(test) for test in tests[var]):
                break
        else:
            raise AssertionError("all choices excluded")
    # Re-evaluate after all later assignments.
    for bucket in tests.values():
        require(all(map(passes, bucket)))
    ans = {evaluate(w, a) for w, a in product(words, suffix)}
    require(len(ans) == len(words) * len(suffix))
    if odd:
        require(all(mul(g, h) != unit for g, h in product(ans, repeat=2)))
    return sum(map(len, tests.values()))


def check_sign_identity():
    # Permutations in S4 give orbits of all three types.
    group = list(permutations(range(4)))
    inverse = {x: tuple(x.index(i) for i in range(4)) for x in group}
    rng = Random(1639)
    counts = Counter()
    for _ in range(180):
        rng.shuffle(group)
        t = set(group[:rng.randrange(1, 24)])
        match = {x for x in t if inverse[x] in t}
        answer = set(match)
        signed = Counter()
        for x in t - match:
            if rng.randrange(2):
                s = 1
                answer.update((x, inverse[x]))
            else:
                s = -1
            signed[x] += s
            signed[inverse[x]] += s
            counts["single"] += 1
        for x in match:
            counts["self" if inverse[x] == x else "paired"] += 1
        for x in group:
            require((x in answer) == (inverse[x] in answer))
            require(2 * (x in answer) - (x in t) - (inverse[x] in t) == signed[x])
    require(len(counts) == 3)
    print("Inversion incidences:", dict(sorted(counts.items())))


def gram_trace(poly, order, power):
    # Exact trace of (P(S)P(S)*)^power for a cyclic shift S.
    terms = Counter()
    for i, a in poly.items():
        for j, b in poly.items():
            terms[(i-j) % order] += a*b
    x = [1] + [0] * (order-1)
    values = [order]
    for _ in range(power):
        y = [0] * order
        for j, u in enumerate(x):
            for k, v in terms.items():
                y[(j+k) % order] += u*v
        x = y
        values.append(order * x[0])
    return values


def check_signing():
    # One small instance of the rational trace routine, without relying on
    # a floating point eigenvalue computation. The even Taylor coefficients
    # of the dilation are twice the traces of powers of the Gram operator.
    n = 12
    theta = Fraction(1, 3)
    order = 2*n
    h = (6*n + 4 + (4*order - 1).bit_length() + 1)//2
    weights = [2*theta**(2*j) / factorial(2*j) for j in range(h+1)]
    rng = Random(331)
    tests = 0
    for _ in range(6):
        poly = {}
        for i in rng.sample(range(n), rng.randrange(5, n+1)):
            scores = []
            for s in (-1, 1):
                poly[i] = s
                moments = gram_trace(poly, order, h)
                scores.append((sum(a*b for a, b in zip(moments, weights)), s))
            best, poly[i] = min(scores)
            tests += 2
            # Upper bound from the stepwise rational recurrence.
            require(best <= (4*order + len(poly)) * (1 + theta**2)**len(poly))
    print(f"Rational trace comparisons: {tests} candidate scores")


if __name__ == "__main__":
    print("Word constraints:", sum(word_assignment(i, b)
          for i, b in product(range(20), (False, True))))
    check_sign_identity()
    check_signing()
