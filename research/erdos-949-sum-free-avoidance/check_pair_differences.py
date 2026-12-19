"""Exact checks of the finite algebra in PAIR-DIFFERENCES.md, using no oracles."""
from fractions import Fraction as F
from itertools import combinations, product


def check(test, detail):
    if not test:
        raise ArithmeticError(detail)


def sum_free(values):
    return all(x+y not in values for x, y in product(values, repeat=2))


def check_schur():
    levels = (1, 2, 3, 4, 5, 6, 10)
    valid = 0
    for mask in product((False, True), repeat=len(levels)):
        red = {p for p, on in zip(levels, mask) if on}
        if 1 in red and sum_free(red):
            q = next((t for t in (2, 3, 5) if 2*t not in red), None)
            check(q is not None and q not in red, red)
            valid += 1
    check(sum_free({1, -2, 7, -7}), "comparison example")
    return valid


def check_rule():
    # For each scale comparison, test the two linear identities on basis vectors.
    count = 0
    for p, t in ((32, 1), (8, 1), (8, 2), (8, 3), (8, 5),
                 (1, 2), (1, 3), (1, 5)):
        for k in range(3):
            x, u, v = (F(i == k) for i in range(3))
            m = (u+v)/2
            ell = p*(u-v)/2
            a = p*(x+m)
            check(a-ell == p*(m+a/p-u), (p, t, k))
            check(F(t, p)*(a-ell) == t*(x+v), (p, t, k))
            count += 1
    return count


def dyadic_unit(t):
    d = t.denominator
    return 0 < t <= 1 and (d & (d-1)) == 0


def check_pigeonhole():
    # Normalize the fixed offset difference to 1 and eliminate the common shift.
    # Test each repetition of a scale, including both repetitions in a triple.
    offsets = (F(0), F(1, 4), F(1, 2))
    cases = pairs = 0
    for scale, q in ((32, 2), (32, 3), (32, 5), (8, 1)):
        for levels in product((scale, 2*scale), repeat=3):
            found = False
            for a, b in combinations(range(3), 2):
                if levels[a] != levels[b]:
                    continue
                found = True
                step = levels[a]*(offsets[b]-offsets[a])
                check(dyadic_unit(q/step), (q, levels, a, b))
                pairs += 1
            check(found, levels)
            cases += 1
    return cases, pairs


def check_difference_list():
    bound = {F(p, 2**j) for p in range(1, 65) for j in range(1, 11)}
    scales = {1, 2, 3, 4, 5, 6, 8, 10, 16, 32, 64}
    # One original difference of size 1. At each step try every earlier
    # independent center from this list, even outside the current block.
    states = {(F(0), F(1))}
    seen = 0
    for depth in range(10):
        for x, y in states:
            check(y-x == F(1, 2**depth), (depth, x, y))
            for p in scales:
                check(p*(y-x)/2 in bound, (depth, p, x, y))
            seen += 1
        if depth < 9:
            states = {((x+a)/2, (y+a)/2) for x, y in states for a in (-2, 0, 1, 3)}
    check(F(1, 2048) not in bound, "depth control")
    return len(bound), seen


if __name__ == "__main__":
    print("Sum-free patterns containing 1:", check_schur())
    print("Scale and basis-vector checks:", check_rule())
    print("Assignments and repeated pairs:", check_pigeonhole())
    print("Distinct multipliers and endpoint pairs:", check_difference_list())
