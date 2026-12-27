"""Sanity checks for the rectangles in the proof of the Cho et al. classification.

Python 3, standard library only. All tests are finite. The proof of the
classification does not depend on these computations.
"""
from itertools import combinations


def rectangle(m):
    if m == 5:
        # A_i = i and B_i = 5+i.
        return [tuple(int(c) for c in word) for word in (
            "0678951234", "8256740193", "2340178956",
            "3401289567", "4012395678",
        )]
    if m < 4:
        raise ValueError("No avoiding rectangle at this width")
    t = 1 if m % 2 == 0 else 2
    p = m - t
    rows = []
    for x in range(p):
        left = [(x + i) % p for i in range(p)]
        right = [p + (j - x) % p for j in range(p)]
        extra = []
        for h in range(2*t):
            j = (2*x + h) % p
            extra.append(right[j])
            right[j] = 2*p + h
        rows.append(tuple(left + right + extra))
    for s in range(t):
        left = [p + (i + s) % p for i in range(p)]
        right = [(j - s) % p for j in range(p)]
        extra = list(range(2*p, 2*m))
        if t == 2:
            h = 2*s
            extra[h], extra[h+1] = extra[h+1], extra[h]
        rows.append(tuple(left + right + extra))
    return rows


def check(m):
    rows = rectangle(m)
    palette = set(range(2*m))
    if len(rows) != m or any(len(r) != 2*m or set(r) != palette for r in rows):
        raise ValueError(("row", m))
    columns = [set(c) for c in zip(*rows)]
    if any(len(c) != m for c in columns):
        raise ValueError(("column", m))
    if any(x.isdisjoint(y) for x, y in combinations(columns, 2)):
        raise ValueError(("rainbow column pair", m))
    for x, y in combinations(rows, 2):
        if m <= 8:
            # Directly inspect the edge sets of every candidate subrectangle.
            for indices in combinations(range(2*m), m):
                if len({r[i] for r in (x, y) for i in indices}) == 2*m:
                    raise ValueError(("rainbow row pair", m, x, y, indices))
        # Independently test the relative permutation cycle lengths.
        successor = dict(zip(x, y))
        odd = 0
        while successor:
            u = next(iter(successor))
            length = 0
            while u in successor:
                u = successor.pop(u)
                length += 1
            odd += length % 2
        if not odd:
            raise ValueError(("no odd cycle", m, x, y))


if __name__ == "__main__":
    for width in range(4, 65):
        check(width)
    print("All tests passed for widths 4 through 64.")
    print("All two-row subrectangles checked directly at widths 4 through 8.")
