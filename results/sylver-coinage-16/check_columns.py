"""Finite cross-check of the column obstruction, using only translated monoids."""

from math import gcd


def gaps_and_minima(a, b):
    # Enumerate up to a consecutive block of a members.
    found, least = {0}, {}
    n = 0
    while len(least) < a:
        if n in found:
            least.setdefault(n % a, n)
            found.update((n + a, n + b))
        n += 1
    return set(range(n)) - found, [least[i] for i in range(a)]


def periodic_matching(a, b):
    """Search all a-periodic incomparable pairings preserving each pair's rays."""
    gaps, least = gaps_and_minima(a, b)
    options = [[] for _ in range(a)]
    for i in range(a):
        for d in sorted(gaps | {-g for g in gaps}):
            j = (i + d) % a
            # The union of i+K and i+d+K, stored by residue minima.
            ray = [min(i + least[(r-i) % a], i+d + least[(r-i-d) % a])
                   for r in range(a)]
            options[i].append((i, j, d, ray))

    def preserves(pair, ray):
        i, j, d, _ = pair
        return ray[j] == ray[i] + d

    def extend(left, pairs):
        if not left:
            return True
        for pair in options[min(left)]:
            i, j, _, ray = pair
            if j not in left or j == i or not preserves(pair, ray):
                continue
            if all(preserves(p, ray) and preserves(pair, p[-1]) for p in pairs):
                if extend(left - {i, j}, pairs + [pair]):
                    return True
        return False

    return extend(set(range(a)), [])


def main():
    checked = positive = 0
    for a in range(2, 13):
        for b in range(a+1, 22):
            if gcd(a, b) != 1:
                continue
            got = periodic_matching(a, b)
            assert got == (a == 2), (a, b, got)
            checked += 1
            positive += got
    print(f"{checked} reduced pairs, {positive} with a periodic matching")


if __name__ == "__main__":
    main()
