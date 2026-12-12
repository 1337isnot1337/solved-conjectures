"""Minimize the total distance to integers on small rational square tilings."""

from functools import lru_cache
from math import gcd


def optimum(width, height, scale, denominator):
    """All integral squares in a width by height rectangle, rescaled."""
    assert width * scale % denominator == height * scale % denominator == 0

    @lru_cache(maxsize=None)
    def solve(profile):
        # Return counts of completions and the least positive cost.
        # Cost is measured in units of 1 / denominator.
        y = min(profile)
        if y == height:
            return 1, 1, None
        x = profile.index(y)
        all_count, zero_count, best = 0, 0, None
        for size in range(1, min(width - x, height - y) + 1):
            if profile[x + size - 1] != y:
                break
            above = profile[:x] + (y + size,) * size + profile[x + size:]
            count, zeros, least = solve(above)
            all_count += count
            rem = size * scale % denominator
            cost = min(rem, denominator - rem)
            if cost == 0:
                zero_count += zeros
                candidate = least
            elif zeros:
                candidate = cost
            else:
                candidate = cost + least
            if candidate is not None:
                best = candidate if best is None else min(best, candidate)
        return all_count, zero_count, best

    result = solve((0,) * width)
    solve.cache_clear()
    return result


def check_arcs():
    # Test both signs and the positive tie convention. Cuts are half-integers
    # in the units of the denominator and hence never hit an endpoint.
    trials = 0
    for p in range(2, 15):
        for x in range(p):
            for size in range(1, 3*p):
                t = size % p
                if 2*t > p:
                    t -= p
                sign = -1 if t < 0 else 1
                start = x + min(0, t)
                hits = 0
                for cut in range(p):
                    hit = (cut - start) % p < abs(t)
                    hits += hit
                    before = (2*x - 2*cut - 1) % (2*p)
                    after = (2*(x+size) - 2*cut - 1) % (2*p)
                    assert after-before == 2*(t - sign*p*hit)
                    trials += 1
                assert hits == abs(t)
    return trials


if __name__ == "__main__":
    print(check_arcs(), "arc increments passed")
    cases = count = 0
    for denominator in range(2, 8):
        for scale in range(1, denominator):
            if gcd(scale, denominator) != 1:
                continue
            for factor in (1, 2):
                total, zero, best = optimum(
                    denominator, factor*denominator, scale, denominator)
                assert zero == 1 and total > zero
                assert best >= 2*denominator
                if scale == 1:
                    assert best == 2*denominator
                cases += 1
                count += total
    print(cases, "boards and scales,", count, "tilings counted with multiplicity")
