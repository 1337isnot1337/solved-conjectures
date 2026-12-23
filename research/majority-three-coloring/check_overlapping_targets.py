"""Exact checks for OVERLAPPING-TARGETS.md."""

from collections import Counter
from itertools import combinations, product


def grid_test():
    # The (i,j) cell uses column j+1 on the diagonal, row i+1 otherwise.
    cells = set(product(range(73), repeat=2))
    lines = [{v for v in cells if v[axis] == k} for axis in range(2) for k in range(73)]
    assert all(len(line) == 73 for line in lines)
    assert set(Counter(v for line in lines for v in line).values()) == {2}
    seen = set()
    incoming = Counter()
    modified_in = Counter()
    for v in cells:
        i, j = v
        index = (73 if i == j else 0) + (i+1) % 73
        row = lines[index]
        assert v not in row
        seen.add(index)
        incoming.update(row)
        # A boundary example. Keep exactly 62 targets, bias the rest toward
        # a fixed set of 13 points on the diagonal. A line uses just one.
        spare = [(t, t) for t in range(13) if (t, t) != v and (t, t) not in row]
        changed = set(sorted(row)[:62]) | set(spare[:11])
        assert len(changed) == 73 and len(changed & row) == 62 and v not in changed
        modified_in.update(changed)
    assert len(seen) == 146 and set(incoming.values()) == {73}
    # The diagonal is a choice of one free cell per row and column.
    assert all(sum(i == j for i, j in line) == 1 for line in lines)
    # After zero to three distinct choices, split each block by a balanced orientation.
    for fixed in range(4):
        a = (73-fixed)//2
        b = 73-fixed-a
        assert (a+2)//3 + (b+2)//3 + min(1, fixed) == 25
    # Check the bound for each possible part size and number of heavy lines.
    # Each cell contributes two incidences. With h heavy lines, at most
    # floor(h^2/4) cells are at intersections of two heavy lines.
    for s in range(1, len(cells)+1):
        c = (s+2)//3
        for h in range(1, 2*s//(c+1)+1):
            upper = min(2*s, s+h*h//4)-h*c
            assert 3*upper <= 2*s
    assert 25*len(lines) > 2*len(cells)//3
    print("Grid:", len(cells), "vertices,", len(lines), "lines.")
    print("Maximum indegree before and after changes:", max(incoming.values()),
          max(modified_in.values()))
    print("Partition savings needed on lines vs upper bound:", 25*len(lines),
          2*len(cells)//3)


def cycles():
    palette = tuple(combinations(range(4), 3))
    for m in range(3, 8):
        # Fix the first list by color symmetry. Count paths by first and last
        # color, then require the closing edge to be proper.
        minimum = 3**m
        for tail in product(palette, repeat=m-1):
            ways = {(c, c): 1 for c in palette[0]}
            for choices in tail:
                nxt = Counter()
                for (a, b), count in ways.items():
                    for c in choices:
                        if b != c:
                            nxt[a, c] += count
                ways = nxt
            number = sum(count for (a, b), count in ways.items() if a != b)
            assert number**3 >= 6**m
            minimum = min(minimum, number)
        assert minimum == 2**m + 2*(-1)**m
        print("Length", m, "minimum", minimum)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    grid_test()
    cycles()
