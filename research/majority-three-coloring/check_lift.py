"""Local lifting lemma for any three vertices of outdegree 3. Python 3.8+."""

from functools import lru_cache
from itertools import combinations, permutations, product

if not __debug__:
    raise SystemExit("Enable assertions")

COLORS = (0, 1, 2)
TRIPLES = tuple(permutations(COLORS))


def layouts(left, start=1):
    """Nondecreasing sequences of nonempty 3-bit masks with given column sums."""
    if not any(left):
        yield ()
        return
    for mask in range(start, 8):
        rest = tuple(left[i] - (mask >> i & 1) for i in COLORS)
        if min(rest) >= 0:
            for suffix in layouts(rest, mask):
                yield (mask,) + suffix


def works(masks, R, incoming):
    """Test one deletion and all possible exterior colors and restrictions."""
    L = range(len(masks))
    V = tuple(v for v in L if v not in R)
    targets = [tuple(i for i in COLORS if not (m >> i & 1)) for m in masks]
    # A value of 3 means avoid the color of the unique target in S.
    restrictions = [
        range(4)
        if len(targets[r]) == 1 and not any((r, u) in incoming for u in R)
        else range(3)
        for r in R
    ]
    for exterior in product(COLORS, repeat=len(V)):
        if exterior and exterior[0] != 0:
            continue  # color symmetry
        c = dict(zip(V, exterior))
        choices = []
        for s in TRIPLES:
            for b in permutations(COLORS, len(R)):
                c.update(zip(R, b))
                # Each vertex of S has outdegree 3, and all its internal
                # wins are against other colors.
                if any(
                    sum(c[v] == s[i] for v in L if masks[v] >> i & 1) > 1
                    for i in COLORS
                ):
                    continue
                for v in V:
                    gained = [s[i] for i in targets[v]]
                    gained.extend(c[r] for r in R if (v, r) in incoming)
                    if 2 * gained.count(c[v]) > len(gained):
                        break
                else:
                    choices.append((s, b))
        for forbidden in product(*restrictions):
            for s, b in choices:
                if all(
                    b[j] != (s[targets[r][0]] if x == 3 else x)
                    for j, (r, x) in enumerate(zip(R, forbidden))
                ):
                    break
            else:
                return False
    return True


def cover(masks):
    L = range(len(masks))
    pairs = tuple(combinations(L, 2))
    candidates = [r for k in range(3) for r in combinations(L, k)]

    @lru_cache(None)
    def resolve(R, incoming):
        return works(masks, R, incoming)

    count = 0
    for bits in product((0, 1), repeat=len(pairs)):
        arcs = [(v, u) if b else (u, v) for b, (u, v) in zip(bits, pairs)]
        for R in candidates:
            # Only arcs into R from other vertices of L are needed.
            incoming = tuple((u, v) for u, v in arcs if v in R)
            if resolve(R, incoming):
                break
        else:
            raise AssertionError((masks, arcs))
        count += 1
    return count


if __name__ == "__main__":
    for name, required, expected in (
        ("transitive", (1, 2, 3), (10, 36_112)),
        ("cyclic", (2, 2, 2), (16, 36_322)),
    ):
        M = list(layouts(required))
        counts = [cover(m) for m in M]
        assert (len(M), sum(counts)) == expected
        print(name, len(M), "layouts,", sum(counts), "orientations")
