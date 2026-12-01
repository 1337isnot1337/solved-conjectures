"""Compare the primitive-difference parametrization with direct square sums."""
from collections import defaultdict
from itertools import combinations
from math import gcd


def direct(start, width):
    pairs = defaultdict(list)
    for a, b in combinations(range(start, start + width + 1), 2):
        pairs[a * a + b * b].append((a, b))
    return {
        tuple(sorted(left + right))
        for same_sum in pairs.values()
        for left, right in combinations(same_sum, 2)
    }


def parametrized(start, width):
    result = set()
    for u in range(2, width + 1):
        for j in range(1, min(u - 1, width * u // start) + 1):
            v = u - j
            if gcd(u, v) != 1:
                continue
            for h in range((2 * start + u - 1) // u, 2 * (start + width) // u + 1):
                for g in range(1, width // u + 1):
                    doubled = (v*h + g*u, v*h - g*u, u*h + g*v, u*h - g*v)
                    if any(x % 2 or not 2*start <= x <= 2*(start+width) for x in doubled):
                        continue
                    values = tuple(sorted(x // 2 for x in doubled))
                    if len(set(values)) == 4:
                        result.add(values)
    return result


if __name__ == '__main__':
    intervals = [(n, h) for n in range(1, 46) for h in range(1, n + 1)]
    intervals.extend([(100, 100), (200, 90), (400, 160), (1000, 240), (4000, 510)])
    nonempty = 0
    for n, h in intervals:
        expected = direct(n, h)
        got = parametrized(n, h)
        if got != expected:
            raise AssertionError((n, h, expected ^ got))
        nonempty += bool(expected)
    print(f'All {len(intervals)} intervals agreed, including {nonempty} with a four-root collision.')
