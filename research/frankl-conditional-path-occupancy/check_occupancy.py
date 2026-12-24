"""Direct maximal-independent-set checks with no transfer matrix or recurrence."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations


def check_host(n, edges, candidates):
    # Use the low n bits for the distinguished path.
    nb = [0] * (n + 3)
    for i, j in edges:
        nb[i] |= 1 << j
        nb[j] |= 1 << i
    full = (1 << (n + 3)) - 1
    fibres = defaultdict(list)
    for t in range(8):
        for word in candidates:
            selected = word | (t << n)
            neighbors = 0
            remaining = selected
            while remaining:
                bit = remaining & -remaining
                remaining ^= bit
                neighbors |= nb[bit.bit_length() - 1]
            if not (neighbors & selected) and (neighbors | selected) == full:
                fibres[t].append(word)
    verify(n, fibres)
    return len(fibres)


def verify(n, fibres):
    for words in fibres.values():
        for i in (n - 8, n - 7):
            c = sum((word >> i) & 1 for word in words)
            assert 2*c <= len(words)
            if n >= 14:
                assert 37*c <= 16*len(words)


def all_exteriors(n):
    path = [(i, i+1) for i in range(n-1)]
    extra = list(combinations(range(n, n+3), 2))
    extra.extend((i, j) for i in (0, n-1) for j in range(n, n+3))
    # Internal vertices cannot be dominated from outside.
    interior = (1 << (n-1)) - 2
    candidates = [w for w in range(1 << n) if not w & (w << 1)
                  and ((w | (w << 1) | (w >> 1)) & interior) == interior]
    count = 0
    for mask in range(1 << len(extra)):
        edges = path + [e for j, e in enumerate(extra) if mask & (1 << j)]
        count += check_host(n, edges, candidates)
    return count


def longer_path(n):
    # The host is a path on n+6 vertices. Enumerate all its subsets.
    full = (1 << (n+6)) - 1
    middle = ((1 << n) - 1) << 3
    fibres = defaultdict(list)
    for s in range(full + 1):
        if not s & (s << 1) and ((s | (s << 1) | (s >> 1)) & full) == full:
            fibres[s & ~middle].append((s & middle) >> 3)
    if n >= 11:
        verify(n, fibres)
    worst = [max(Fraction(sum((w >> i) & 1 for w in words), len(words))
                 for words in fibres.values()) for i in range(n)]
    best = min(max(x, y) for x, y in zip(worst, worst[1:]))
    if n < 11:
        assert best > Fraction(1, 2)
    elif n < 14:
        assert best == Fraction(1, 2)
    else:
        assert best == Fraction(16, 37)
    return best


if __name__ == "__main__":
    for n in range(2, 17):
        print(n, longer_path(n))
    print("Nonempty traces over 1536 hosts:", sum(all_exteriors(n) for n in (11, 14, 16)))
