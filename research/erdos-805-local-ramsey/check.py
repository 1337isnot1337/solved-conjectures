"""Exact checks on the merge estimate. The asymptotic proof is in PROOF.md."""

from fractions import Fraction as Q
from itertools import combinations
from math import comb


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


if __name__ == "__main__":
    check_overlap()
    check_exponents()
    check_rounding()
