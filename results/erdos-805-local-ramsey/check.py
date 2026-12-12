"""Supplementary checks on the lower and upper bounds for local Ramsey graphs."""

from collections import defaultdict
from functools import lru_cache
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, log


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def check_overlap():
    # Enumerate unordered pairs of four-sets, independently of the estimate.
    for q in range(4, 13):
        sets = list(map(frozenset, combinations(range(q), 4)))
        counts = {2: 0, 3: 0}
        for left, right in combinations(sets, 2):
            t = len(left & right)
            if t in counts:
                counts[t] += 1
        for t, count in counts.items():
            require(2 * count == comb(q, 4) * comb(4, t) * comb(q - 4, 4 - t),
                    (q, t, count))
            require(2 * comb(4, 2) - comb(t, 2) == {2: 11, 3: 9}[t], t)
    print("Four-set overlap counts and joint edge counts checked for q = 4,...,12.")


def check_exponents():
    # a = T^x. After division by the list count exponent q*T*h,
    # two endpoints suffice for each affine T exponent on [0,1].
    intercepts = []
    for t in (2, 3, 4):
        for x in (0, 1):
            needed = (2 * comb(t, 2) + 1 + Q(x, 2)) / (t - 1)
            intercepts.append(needed - Q(x, 6))
            log_slack = 20 * (t - 1) - 6 * comb(t, 2) - 2
            require(log_slack > 0, (t, log_slack))
    exponent = max(intercepts)
    require(exponent == Q(13, 3), exponent)
    # One power of T for the depth count. The order quarters at each step.
    leading = (1 + exponent + Q(1, 12)) / 2
    require(leading == Q(65, 24), leading)
    print(f"Minimum constant exponent of T with a^(1/6) is {exponent}.")
    print(f"Integrated leading coefficient is {leading}.")


def check_rounding():
    # All integer orders SOUGHT in this finite range, including near the base.
    for L in (4, 5, 10, 32, 100, 1024):
        for s in range(2, 10001):
            a = ((L + 1) * s + 4 * L - 1) // (4 * L)
            require(1 <= a < s and (400 * L - 12) * a >= 100 * L * s,
                    (s, L, a))
    for T in range(2, 10001):
        s, total = T, 0
        while s != 1:
            s = (s + 1) // 2
            total += s
        require(total <= T + (T - 1).bit_length(), T)
    print("Rounded four-way orders and accumulated halving costs checked.")


def check_signals():
    theta = Q(7, 8)
    epsilon = Q(1, 50)
    require(1 - 2 * (2 * epsilon + (epsilon + 1 - theta) / theta) > Q(1, 2),
            "overlap margin")
    require(theta * theta / 2 > 2 * epsilon, "minimax margin")
    require(2 * (9 + 9 + 49 + 1) <= 12**2, "Pinsker constant")
    require(12**2 * 200 == 4 * 7200, "quadratic estimate")
    require(3 * 1440000 + 1200 <= 5000000, "entropy budget")

    # Exact trimming and filling on a nonuniform space for all pairs of
    # probability vectors with denominator eight and three coordinates.
    base = (Q(1, 2), Q(1, 4), Q(1, 4))
    tests = [tuple(Q(x, 8) / p for x, p in zip((i, j, 8-i-j), base))
             for i in range(9) for j in range(9-i)]

    def mass(f):
        return sum(p * a for p, a in zip(base, f))

    for x, y in product(tests, repeat=2):
        mean = [(a + b) / 2 for a, b in zip(x, y)]
        residual = [1 - theta * min(m, 1) for m in mean]
        signals = []
        for f in (x, y):
            kept = [theta * a / max(m, 1) for a, m in zip(f, mean)]
            fill = (1 - mass(kept)) / mass(residual)
            z = [a + fill * b for a, b in zip(kept, residual)]
            require(mass(z) == 1 and 0 <= min(z) <= max(z) <= 12, z)
            signals.append(z)
        require(all(a + b == 2 for a, b in zip(*signals)), signals)
    print(f"Checked balanced signals for {len(tests)**2} pairs of tests.")


def check_entropy():
    # Full outcome table for four children with binary observations.
    # The sign of the second update depends on earlier observations.
    pairs = list(combinations(range(4), 2))
    atoms = []
    for signs in product((-1, 1), repeat=6):
        p = [Q(1, 2)] * 4
        for k, (i, j) in enumerate(pairs):
            s = signs[k]
            p[i] += s * min(p[i], 1-p[i]) / 2
            p[j] += s * (-1)**signs[:k].count(1) * min(p[j], 1-p[j]) / 2
        for vertices in product((0, 1), repeat=4):
            weight = Q(1, 64)
            for x, a in zip(vertices, p):
                weight *= a if x else 1-a
            atoms.append((signs + vertices, weight))
    require(sum(p for _, p in atoms) == 1, "outcome mass")

    for chosen in ((0, 1, 2, 3), (0, 2, 3), (1, 3)):
        # Condition both on signals and on the chosen vertices.
        event = lambda a: (sum(a[:6]) >= 0 and
                           len({a[6+i] for i in chosen}) == 1)
        prob = sum(p for a, p in atoms if event(a))
        cost = -log(prob)

        @lru_cache(None)
        def stats(cols):
            original, selected = defaultdict(int), defaultdict(int)
            for a, p in atoms:
                key = tuple(a[i] for i in cols)
                original[key] += p
                if event(a):
                    selected[key] += p
            divergence = sum(float(p / prob) * log(p / (prob * original[k]))
                             for k, p in selected.items())
            entropy = -sum(float(p / prob) * log(p / prob) for p in selected.values())
            return divergence, entropy

        def info(h, i, j):
            x, y = frozenset((i,)), frozenset((j,))
            return (stats(h | x)[1] + stats(h | y)[1]
                    - stats(h)[1] - stats(h | x | y)[1])

        history = frozenset()
        incident = other = charged = signal = reveal = 0.0
        for i in range(4):
            for j in range(i+1, 4):
                z = pairs.index((i, j))
                nxt = history | {z}
                signal += stats(nxt)[0] - stats(history)[0]
                for k in chosen:
                    if k < i:
                        continue
                    if k in (i, j):
                        incident += stats(nxt | {6+k})[0] - stats(history | {6+k})[0]
                    else:
                        other += info(history, z, 6+k)
                if i in chosen and j in chosen:
                    charged += info(nxt, 6+i, 6+j)
                history = nxt
            if i in chosen:
                for j in chosen:
                    if j > i:
                        other += info(history, 6+i, 6+j)
                nxt = history | {6+i}
                reveal += stats(nxt)[0] - stats(history)[0]
                history = nxt
        require(abs(signal + reveal - cost) < 1e-9, "chain rule")
        require(incident + other <= 2 * cost + 1e-9, "potential")
        require(0 < charged <= other + 1e-9, "allocation of information")
    print(f"Checked entropy accounting on {len(atoms)} outcomes and three index sets.")


if __name__ == "__main__":
    check_signals()
    check_entropy()
    check_overlap()
    check_exponents()
    check_rounding()
