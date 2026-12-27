"""Compute the joint omission bounds for the three six-symbol patterns."""
from classes import edges, matches

PATTERNS = (
    "A......BCB..A..D.DC..E...FED.......CE.F.....CFD.F.B...AE",
    "A......BCB..A..E.DC...F...EDF......CED...C...FE.D..B..AF",
    "A.....DBCB..D....ACF..B...FD..CE...CEB....E..F.C.EB...AD",
)


def possibilities(word):
    known = edges(word)
    rows, columns, symbols = set(range(7)), set(range(8)), set(range(6))
    cells = {(r, a) for r in rows for a in columns} - {(r, a) for r, a, t in known}
    pairs = {(t, a) for t in symbols for a in columns} - {(t, a) for r, a, t in known}
    together = {e: cells - {e} for e in cells}
    across = {e: pairs.copy() for e in cells}

    # Record the simultaneous assignments excluded by any matching of five.
    for t in symbols:
        for match in matches(known, t):
            spare_rows = rows - {r for r, a, s in match}
            spare_columns = columns - {a for r, a, s in match}
            for r in spare_rows:
                for a in spare_columns:
                    if (r, a) not in cells:
                        continue
                    for other in spare_columns - {a}:
                        across[r, a].discard((t, other))
                        for b in spare_rows - {r}:
                            together[r, a].discard((b, other))

    # The positions for one external symbol use distinct rows and columns.
    def visit(r, free, other_cells, other_pairs):
        if r == 7:
            yield 8 - len(free), len(other_cells), len(other_pairs)
            return
        yield from visit(r+1, free, other_cells, other_pairs)
        for a in free:
            if (r, a) in cells:
                yield from visit(r+1, free - {a}, other_cells & together[r, a],
                                 other_pairs & across[r, a])

    yield from visit(0, columns, cells, pairs)


if __name__ == "__main__":
    profile = [set() for _ in range(8)]
    for word in PATTERNS:
        counts = [0]*8
        for w, p, q in possibilities(word):
            counts[w] += 1
            profile[w].add((p, q))
        print(word, counts)
    for w, options in enumerate(profile):
        frontier = sorted((p, q) for p, q in options
                          if not any(a >= p and b >= q and a+b > p+q
                                     for a, b in options))
        print(w, frontier)
