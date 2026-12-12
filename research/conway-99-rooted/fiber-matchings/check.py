"""Finite checks for the rooted cube argument. Uses only the standard library."""

from collections import Counter
from itertools import combinations, permutations


def pair(a, b):
    assert a != b
    return tuple(sorted((a, b)))


def high_rows(a, b, w):
    # Use consecutive integer labels for mates.
    sites = (a, a ^ 1, b, b ^ 1, w)
    assert len(set(sites)) == 5
    fixed = {pair(a, a ^ 1), pair(b, b ^ 1)}
    for tail in permutations(sites[1:]):
        if tail[0] > tail[-1]:
            continue
        path = (a,) + tail
        cycle = {pair(i, j) for i, j in zip(path, path[1:] + (a,))}
        if fixed <= cycle and pair(a, b) not in cycle:
            yield frozenset(cycle - fixed)


def check_five():
    # 0,1 = a,A, 2,3 = b,B, 4,5 = w,W.
    rows = list(high_rows(0, 2, 4))
    assert len(rows) == 3
    assert set(rows) == {
        frozenset({(0, 4), (2, 4), (1, 3)}),
        frozenset({(0, 3), (2, 4), (1, 4)}),
        frozenset({(0, 4), (1, 2), (3, 4)}),
    }
    # Receiver Aw at x has the neighbor ab in F_a. A high row with
    # that property must also have the forbidden neighbor bw.
    candidates = [
        row
        for w in range(14)
        if w not in (0, 1, 4, 5)
        for row in high_rows(1, 4, w)
        if (0, 2) in row
    ]
    assert len(candidates) == 1 and (2, 4) in candidates[0]
    print("Three five-cycle completions. Unique high receiver conflicts.")


def partitions():
    for short in combinations(range(8), 2):
        pool = set(range(8)) - set(short)
        start = min(pool)
        for others in combinations(pool - {start}, 2):
            triple = (start, *others)
            blocks = (short, triple, sorted(pool - set(triple)))
            yield frozenset(edge for block in blocks for edge in combinations(block, 2))


def has_matching(points, edges):
    if not points:
        return True
    i = min(points)
    return any(
        (i, j) in edges and has_matching(points - {i, j}, edges)
        for j in points - {i}
    )


def check_eight():
    parts = list(partitions())
    assert len(set(parts)) == 280 and all(len(p) == 7 for p in parts)
    all_edges = set(combinations(range(8), 2))
    # Every first partition is equivalent to this one by relabeling.
    p = parts[0]
    others = [q for q in parts if not q & p]
    assert len(others) == 36
    assert all(has_matching(set(range(8)), all_edges - p - q) for q in others)
    results = Counter(
        has_matching(set(range(8)), all_edges - p - q - r)
        for q, r in combinations(others, 2)
        if not q & r
    )
    assert results == {False: 36}
    print("36 orthogonal pairs at a fixed partition. No mate matching remains.")


def check_counts():
    # Nonnegative integer triples (c,u,h) allowed by the site counts.
    for c in range(4):
        for u in range(3):
            for h in range(3):
                used = 3 * c + 4 * u
                if used > 10 or (used == 10 and h != 2):
                    continue
                if h == 2 and used == 9:
                    continue
                assert c + u <= 2 + (c == 3) + (h == 2)
    n = 99 * 84 // 2
    assert 11 * n // 16 == 2858
    assert (11 * n - n) // 16 == 2598
    print("Cube bounds 2858 and 2598 (prism-free).")


if __name__ == "__main__":
    check_five()
    check_eight()
    check_counts()
