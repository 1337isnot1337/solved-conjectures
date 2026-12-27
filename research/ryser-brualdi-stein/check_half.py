"""Direct search for a closed array. No reservation of prior matchings is used.

At every step choose one known cell of each symbol in all possible ways,
then test the row and column conditions. Run with Python 3.11 or newer.
"""
from itertools import product
from sys import argv


def requirements(h, cells):
    by_symbol = [[] for _ in range(h)]
    for cell, k in cells.items():
        by_symbol[k].append(cell)
    asked = set()
    for matching in product(*by_symbol):
        rows = {r for r, c in matching}
        if len(rows) != h:
            continue
        cols = {c for r, c in matching}
        if len(cols) != h:
            continue
        r, = set(range(h+1)) - rows
        for c in set(range(h+2)) - cols:
            if (r, c) not in cells:
                asked.add((r, c))
    return asked


def find_closed(h):
    visited = 0

    def visit(cells):
        nonlocal visited
        visited += 1
        demands = requirements(h, cells)
        if not demands:
            return cells
        named = set(x for (i, j), x in cells.items() if i != j or x != i)
        symbols = set(range(h))
        rep = named.copy()
        if named != symbols:
            rep.add(min(symbols - named))

        # Prefer the smallest actual domain, then the last row and column.
        choice = None
        for r, c in sorted(demands, reverse=True):
            if r < h and r not in named or c < h and c not in named:
                raise AssertionError("unnamed input")
            options = symbols - {x for (i, j), x in cells.items() if r == i or c == j}
            if not options:
                return None
            if choice is None or len(options) < len(choice[1]):
                choice = ((r, c), options)
        cell, allowed = choice
        for s in sorted(allowed & rep):
            witness = visit(cells | {cell: s})
            if witness is not None:
                return witness
        return None

    answer = visit({(i, i): i for i in range(h)})
    return answer, visited


if __name__ == "__main__":
    end = int(argv[1]) if len(argv) == 2 else 5
    if end < 0:
        raise SystemExit("Use a nonnegative upper bound.")
    for h in range(end+1):
        found, count = find_closed(h)
        if found is not None:
            print("Closed array at", h, "nodes", count, flush=True)
            for r in range(h+1):
                print("".join(chr(65+found[r, c]) if (r, c) in found else "."
                              for c in range(h+2)))
            raise SystemExit(2)
        print("Excluded", h, "nodes", count, flush=True)
