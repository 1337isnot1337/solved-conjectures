"""Finite checks of the directed midpoint lemma and its two-row application."""

from collections import Counter
from itertools import combinations_with_replacement


def subsets(size, *, origin=False):
    for mask in range(1, 1 << size, 2 if origin else 1):
        yield {x for x in range(size) if mask & (1 << x)}


def sums(first, second):
    return {a + b for a in first for b in second}


def check_displacements(size):
    """Use doubled coordinates. The upper and lower endpoint sets may differ."""
    tested = 0
    for upper in subsets(size):
        for lower in subsets(size):
            centers = {u + v for u in upper for v in lower if u >= v}
            # Differences from an even center are even, and likewise for odd.
            for parity in range(2):
                group = sorted(x for x in centers if x % 2 == parity)
                for indices in subsets(len(group)):
                    chosen = {group[i] for i in indices}
                    up = {2 * u - x for x in chosen for u in upper if 2 * u >= x}
                    down = {x - 2 * v for x in chosen for v in lower if x >= 2 * v}
                    if len(up & down) < len(chosen):
                        raise ArithmeticError(("midpoints", upper, lower, chosen))
                    tested += 1
    return tested


def check_forbidden(size):
    """Check every possible intermediate deletion, separately at each total."""
    tested = 0
    for starts in subsets(size):
        for steps in subsets(size):
            middle = sums(starts, steps)
            double = sums(steps, steps)
            for mask in range(1 << (2 * size - 1)):
                excluded = {i for i in range(2 * size - 1) if mask & (1 << i)}
                blocked = sums(excluded, steps)
                counts = Counter(2 * a + d for a in starts for d in double
                                 if a + d not in blocked)
                pairs = Counter(a + b for a, b in combinations_with_replacement(
                    middle - excluded, 2))
                if counts - pairs:
                    raise ArithmeticError(("forbidden", starts, steps, excluded))
                tested += 1
    return tested


def check_rows(n):
    """All rows of increments, all bottom starts, all shifts including truncation."""
    tested = 0
    box = set(range(n))
    for starts in subsets(n, origin=True):
        for horizontal in subsets(n, origin=True):
            x = sums(starts, horizontal) & box
            double = sums(horizontal, horizontal) & box
            bottom = sum(u + h < n for u in starts for h in double)
            for vertical in [set(), *subsets(n)]:
                mixed = sums(horizontal, vertical) & box
                base = sums(starts, vertical) & box
                for shift in range(n + 1):
                    top = {u + shift for u in starts if u + shift < n}
                    y = (base | sums(top, horizontal)) & box
                    # Count directly with the actual top starts before shifting back.
                    targets = Counter(2 * u + h for u in starts for h in mixed
                                      if u + h < n)
                    upper = Counter(2 * v + h - shift for v in top for h in double
                                    if v + h < n)
                    pairs = Counter(i + j for i in x for j in y)
                    pairs.update(2 * i + shift for i in x if i + shift in y)
                    if (targets + upper) - pairs:
                        raise ArithmeticError(("mixed", starts, horizontal, vertical, shift))
                    total = len(x) + len(y)
                    score = bottom + sum(targets.values()) + 2 * sum(upper.values())
                    if 2 * score > total * (total + 2):
                        raise ArithmeticError(("weighted", starts, horizontal, vertical, shift))
                    tested += 1
    return tested


if __name__ == "__main__":
    print("directed midpoint instances", check_displacements(6))
    print("forbidden-set instances", check_forbidden(4))
    print("shifted two-row instances", sum(check_rows(n) for n in range(1, 6)))
