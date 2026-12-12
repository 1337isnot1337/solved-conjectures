"""Check the extra three- and four-row restrictions in the note."""

from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from three_check import extend, forbidden, options, pair, triples


def links(counts, internal=False):
    """Use the earlier bit-mask checker only on three rows."""
    groups = []
    if internal:
        for i in range(3):
            groups.append([pair(*p) for p in combinations(range(3*i, 3*i+3), 2)])
    groups.extend(options(i, j, c) for (i, j), c in zip(combinations(range(3), 2), counts))
    return {sum(masks) for masks in extend(groups, forbidden(3))}


def old_links():
    """The nine original vertex links and the three from a fresh row."""
    edges = triples(4)
    return {sum(pair(x, y) for x, y in combinations(range(9), 2)
                if tuple(sorted((x, y, z))) in edges) for z in range(12)}


def excluded(edges, n=13):
    """Test the three small forbidden configurations directly."""
    vertices = range(n)
    for k, minimum in [(4, 3), (5, 5)]:
        for subset in combinations(vertices, k):
            if sum(e in edges for e in combinations(subset, 3)) >= minimum:
                return True
    for u, v in combinations(vertices, 2):
        pages = [x for x in vertices if tuple(sorted((u, v, x))) in edges]
        if any(e in edges for e in combinations(pages, 3)):
            return True
    return False


def cross(i, j):
    return [(3*i+s, 3*j+t, 12) for s in range(3) for t in range(3)]


def check():
    banned = forbidden(2)
    count = 0
    for four_pairs in combinations(combinations(range(6), 2), 4):
        mask = sum(pair(x, y) for x, y in four_pairs)
        if not any(mask & b == b for b in banned):
            count += 1
    assert count == 36
    print("Two rows:", count, "possible tight links at equal masses.")
    assert not links((4, 4, 0)) and not links((4, 2, 2))
    full = links((2, 2, 2), internal=True)
    assert full == old_links() and len(full) == 12
    print("Three rows: (4,4,0) and (4,2,2) excluded, 12 full links identified.")

    four = links((4, 3, 1))
    orientations = set()
    assert len(four) == 3
    for mask in four:
        part = frozenset((x, y-3) for x in range(3) for y in range(3, 6) if mask & pair(x, y))
        orientations.update([part, frozenset((v, u) for u, v in part)])
    assert len(orientations) == 6
    print("(4,3,1) gives three links with six distinct oriented four-pair blocks.")

    for counts, extra in [((3, 3, 2), 756), ((4, 3, 1), 9)]:
        attempts = 0
        seeds = links(counts)
        assert len(seeds) == 3
        for mask in seeds:
            added = {(x, y, 12) for x, y in combinations(range(9), 2) if mask & pair(x, y)}
            base = triples(4) | added
            if counts == (3, 3, 2):
                for e in cross(0, 3):
                    for more in combinations(cross(1, 3), 3):
                        assert excluded(base | {e} | set(more))
                        attempts += 1
            else:
                copy = {(x, y+3, 12) for x, y, _ in added if y >= 6}
                for e in cross(2, 3):
                    assert excluded(base | copy | {e})
                    attempts += 1
        assert attempts == 3*extra
        print(counts, attempts, "four-row extensions excluded.")


BASE = triples(3)
LARGE = triples(4)


def base_with_links(types):
    edges = set(BASE)
    for i, t in enumerate(types):
        for x, y in combinations(range(9), 2):
            if tuple(sorted((x, y, t))) in LARGE:
                edges.add((x, y, 9+i))
    return edges


def shifted(t, i):
    return (t + (t//3 != i)) % 3


def possible(u, v):
    """Predicted completions. Types 9..11 are the fresh-row links."""
    if min(u, v) < 9:
        return [tuple(x for x in range(9) if tuple(sorted((u, v, x))) in LARGE)]
    if u == v:
        return [()]
    if (u+1) % 3 != v % 3:
        u, v = v, u
    # No arc, or the arc from u to v.
    return [tuple(range((v+1) % 3, 9, 3)), tuple(range(v % 3, 9, 3))]


def arc(u, v, flag):
    if (u+1) % 3 != v % 3:
        return False
    return flag if min(u, v) >= 9 else u//3 == v//3


def coefficient(types, flags):
    """Index flags by the three unordered pairs in lexicographic order."""
    arcs = {(i, j) for (u, v), flag in zip(combinations(range(3), 2), flags)
            for i, j in [(u, v), (v, u)] if arc(types[i], types[j], flag)}
    colors = [t % 3 for t in types]
    if len(set(colors)) == 3:
        return 1 - len(arcs) + 3*(len(arcs) == 3)
    if len(set(colors)) == 2:
        i = next(i for i, c in enumerate(colors) if colors.count(c) == 1)
        return int(sum(u == i for u, _ in arcs) == 1)
    return 0


def simultaneous():
    pairs = 0
    for u in (0, 9):
        for v in range(12):
            base = base_with_links([u, v])
            rows = [i for i in range(3) if shifted(u, i) != shifted(v, i)]
            choices = [range(3*i, 3*i+3) for i in rows]
            allowed = {s for s in product(*choices)
                       if not excluded(base | {(x, 9, 10) for x in s})}
            assert allowed == set(possible(u, v)), (u, v, allowed)
            pairs += len(allowed)
    print("Saturated pairs:", pairs, "patterns after fixing the first color and row.")

    tests = 0
    representatives = [(0, u, v) for u, v in combinations_with_replacement(range(12), 2)]
    representatives.extend([(9, 9, 9), (9, 9, 10), (9, 10, 10), (9, 10, 11)])
    for types in representatives:
        choices = [possible(u, v) for u, v in combinations(types, 2)]
        for flags in product(*(range(len(group)) for group in choices)):
            edges = base_with_links(types)
            for (i, j), group, flag in zip(combinations(range(3), 2), choices, flags):
                edges.update((x, 9+i, 9+j) for x in group[flag])
            tests += 1
            value = coefficient(types, flags)
            if value < 1:
                assert excluded(edges | {(9, 10, 11)}), (types, flags)
            if value < 0:
                assert excluded(edges), (types, flags)
    print("Saturated triples:", tests, "patterns checked.")


if __name__ == "__main__":
    check()
    simultaneous()
