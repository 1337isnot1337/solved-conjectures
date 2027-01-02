#!/usr/bin/env python3
"""Exact rank-three kernel certificate for the absence of a two-count five-star.

The proof in TENSOR-SECTIONS.md reduces the remaining case to the two
bridgeless cubic multigraphs on four vertices. Five incoming ports occur
at subdivision vertices. This enumerates only their 252 subdivision
distributions, not arbitrary graphs. Two explicit boundaries suffice.
All arithmetic is over F_5 and uses only Python's standard library.
"""

from collections import Counter
from itertools import product


KERNELS = {
    "K4": ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)),
    "double-square": ((0, 1), (0, 1), (2, 3), (2, 3), (0, 2), (1, 3)),
}
BOUNDARIES = ((1, 1, 1, 1, 1), (1, 1, 1, 3, 4))
EXPECTED = {
    "K4": {0: 36, 2: 6, 4: 72, 6: 66, 7: 24, 8: 48},
    "double-square": {0: 66, 2: 12, 4: 60, 5: 8, 6: 54, 8: 20, 9: 16, 12: 16},
}


def compositions(total, parts):
    """All weak compositions, with labeled parts."""
    if parts == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in compositions(total - first, parts - 1):
            yield (first,) + rest


def flow_count(kernel, subdivisions, boundary):
    """Count flows by six path starts and the four kernel equations.

    Paths follow their listed kernel orientation. An incoming port value
    b increases the path current by b. Ports are ordered first by kernel
    edge, then along that path. Start plus every prefix must be nonzero.
    """
    assert len(kernel) == len(subdivisions) == 6
    assert sum(subdivisions) == len(boundary) == 5
    assert all(1 <= value <= 4 for value in boundary)
    assert sum(boundary) % 5 == 0
    offset = 0
    domains = []
    shifts = []
    for count in subdivisions:
        prefixes = [0]
        for value in boundary[offset:offset + count]:
            prefixes.append((prefixes[-1] + value) % 5)
        offset += count
        shifts.append(prefixes[-1])
        domains.append(tuple(
            start for start in range(1, 5)
            if all((start + prefix) % 5 != 0 for prefix in prefixes)
        ))
    answer = 0
    for starts in product(*domains):
        divergence = [0] * 4
        for (source, target), start, shift in zip(kernel, starts, shifts):
            divergence[source] += start
            divergence[target] -= start + shift
        if all(value % 5 == 0 for value in divergence):
            answer += 1
    return answer


def main():
    distributions = tuple(compositions(5, 6))
    assert len(distributions) == 252
    for name, kernel in KERNELS.items():
        histogram = Counter()
        second_counts = Counter()
        for distribution in distributions:
            first = flow_count(kernel, distribution, BOUNDARIES[0])
            histogram[first] += 1
            if first == 2:
                second = flow_count(kernel, distribution, BOUNDARIES[1])
                second_counts[second] += 1
                assert second != 2, (name, distribution)
        assert dict(histogram) == EXPECTED[name]
        assert sum(second_counts.values()) == histogram[2]
        print(f"{name}: 252 distributions; first-count-two cases "
              f"{histogram[2]}; second counts {dict(sorted(second_counts.items()))}")
    print("Exact two-star rank-three certificate passed.")


if __name__ == "__main__":
    main()
