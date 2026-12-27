"""Exhaustive small graph cross-check for the four- and five-label arguments.

Labels increase in mass *valuation*. An entry in {-1,0,1} records a depth
cycle's alternating sign on the corresponding ordinary pair, or its absence.
The tests keep necessary conditions only. The file does not check valuations
on the original curve or any statement about auxiliary edges.
"""

from collections import Counter
from itertools import combinations, product


def possible_rectangle(signs):
    # Each row support meets the other (and likewise for columns), so the
    # coarse/coarse pair must consist of the two smallest labels. The two
    # mixed pairs must be the smallest pairs in their unions with fine/fine.
    coarse = (0, 1)
    if coarse not in signs:
        return False
    fine, = (e for e in signs if e != coarse and signs[e] == signs[coarse])
    mixed = (e for e in signs if signs[e] != signs[coarse])
    return all(list(e) == sorted(set(e) | set(fine))[:2] for e in mixed)


def classify(n, signs):
    length = len(signs)
    degree = [0] * n
    delta = [0] * n
    for (a, b), s in signs.items():
        degree[a] += 1
        degree[b] += 1
        delta[a] += s
        delta[b] += s
    if 0 in degree:
        return "unused label"
    if 0 in delta and any(delta):
        return "proper nonzero relation"
    # Signed mass identity expressed in consecutive strictly positive gaps.
    suffix = [sum(delta[i:]) for i in range(1, n)]
    if any(suffix) and (min(suffix) >= 0 or max(suffix) <= 0):
        return "ordered values"
    if 2 * degree[-1] > length:
        return "highest label"
    # Each triangle forces two neighbours of its low pair in the depth cycle.
    neighbours = {e: set() for e in signs}
    for a, b, c in combinations(range(n), 3):
        low, x, y = (a, b), (a, c), (b, c)
        if low in signs and x in signs and y in signs:
            for e in (x, y):
                if signs[e] == signs[low]:
                    return "triangle signs"
                neighbours[low].add(e)
                neighbours[e].add(low)
    if any(len(adjacent) > 2 for adjacent in neighbours.values()):
        return "triangle adjacencies"
    if length == 4 and not possible_rectangle(signs):
        return "rectangle"
    return "unexcluded"


def main():
    for n in (4, 5):
        pairs = list(combinations(range(n), 2))
        counts = Counter()
        for assignment in product((-1, 0, 1), repeat=len(pairs)):
            if sum(assignment) or assignment.count(1) < 2:
                continue
            signs = {e: s for e, s in zip(pairs, assignment) if s}
            reason = classify(n, signs)
            assert reason != "unexcluded", (n, signs)
            counts[reason] += 1
        assert sum(counts.values()) > 0
        print(f"{n} labels, {sum(counts.values())} balanced sign assignments")
        for reason in sorted(counts):
            print(f"  {reason} {counts[reason]}")


if __name__ == "__main__":
    main()
