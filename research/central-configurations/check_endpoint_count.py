"""Finite partition checks for the contact-path argument in endpoint-count.md."""

from collections import Counter
from itertools import combinations, permutations, product

CORE = frozenset("ABCD")
OUTSIDE = "HIJK"


def extend(blocks, remaining):
    """Extend a fixed partition on the core by the next labelled outsider."""
    if not remaining:
        if blocks[0] - CORE:  # distinguished class requires an outsider
            yield blocks
        return
    first, rest = frozenset(remaining[:1]), remaining[1:]
    for i, block in enumerate(blocks):
        yield from extend(blocks[:i] + (block | first,) + blocks[i + 1 :], rest)
    yield from extend(blocks + (first,), rest)


def used(blocks):
    possible = [b for b in blocks if len(b) >= 3 and len(b - CORE) >= 2]
    for size in range(1, len(possible) + 1):
        for chosen in combinations(possible, size):
            if any("H" in block for block in chosen):
                yield chosen


def count():
    xs = list(extend(tuple(map(frozenset, ["BC", "A", "D"])), OUTSIDE))
    ys = list(extend(tuple(map(frozenset, ["AB", "C", "D"])), OUTSIDE))
    tested = Counter()
    for u, v in product(xs, ys):
        if any(len(b & c) > 1 for b in u for c in v):
            continue
        tested["compatible"] += 1
        for x, y in product(used(u), used(v)):
            tested["choices"] += 1
            assert len(x) == len(y) == 1
            left, right = x[0], y[0]
            bodies = left | right
            if max(len(left - CORE), len(right - CORE)) > 2:
                assert (bodies & CORE) <= {"D"}
                tested["one core label or fewer"] += 1
                continue
            assert len(left - CORE) == len(right - CORE) == 2
            # For all odd j other than ±1 the four counts would be nonzero.
            assert not CORE <= bodies
            for j in (-1, 1):
                delta = dict(zip("ABCD", (j + 1, j - 1, 1 - j, -1 - j)))
                if any(delta[c] and c not in bodies for c in CORE):
                    continue
                tested["supported"] += 1
                block, = (b for b in (left, right) if "D" in b)
                assert block & CORE == {"D"}
                other, = block - {"D", "H"}
                assert other not in left & right
                # A positive even stretch on three bodies must use two pairs.
                for first, last in permutations(combinations(sorted(block), 2), 2):
                    if (other in first) != (other in last):
                        continue
                    if 2 * ((int("D" in last)) - int("D" in first)) != delta["D"]:
                        continue
                    tested["orders"] += 1
                    assert j == 1
                    assert set(first) == {"D", other}
                    assert set(last) == {"H", other}
                    # The proof uses the strict inequality d_H > d_D.
                    # The last edge has both endpoints at depth at least t'.
                    # Hence the first difference also has depth at least t'.
    assert tested["orders"]
    print("partition counts", len(xs), len(ys), dict(tested))


if __name__ == "__main__":
    count()
