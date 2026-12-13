"""Complete at least 73 specified adjacency rows for srg(99,14,1,2)."""

import json
import sys
from fractions import Fraction
from itertools import combinations, product


def bit(row, j):
    return (row >> j) & 1


def consistent(rows, k):
    """Check the graph equation on every pair of specified full rows."""
    given = [i for i, row in enumerate(rows) if row is not None]
    for i in given:
        a = rows[i]
        if a.bit_count() != k or bit(a, i):
            return False
        for j in given:
            if j >= i:
                break
            b = rows[j]
            if bit(a, j) != bit(b, i) or (a & b).bit_count() + bit(a, j) != 2:
                return False
    return True


def forced_rows(rows, k):
    """Return all rows, or None for a failed or ambiguous step. See NEXT.md."""
    rows = rows.copy()
    missing = {i for i, r in enumerate(rows) if r is None}
    known = [i for i, r in enumerate(rows) if r is not None]
    while missing:
        bases = {v: sum(bit(rows[i], v) << i for i in known) for v in missing}
        v = max(missing, key=lambda j: (bases[j].bit_count(), -j))
        d = k - bases[v].bit_count()
        if d < 0 or d >= len(missing) or d > 5:
            return None
        missing.remove(v)
        checks = [(rows[i], 2 - bit(rows[i], v) - (rows[i] & bases[v]).bit_count())
                  for i in known]
        for neighbors in combinations(sorted(missing), d):
            x = sum(1 << j for j in neighbors)
            if all((r & x).bit_count() == count for r, count in checks):
                if rows[v] is not None:
                    return None
                rows[v] = bases[v] | x
        if rows[v] is None:
            return None
        known.append(v)
    return rows if consistent(rows, k) else None


def eliminate(system, n):
    """Exact row reduction, treating the final n columns as right sides."""
    pivots = {}
    for j in range(n):
        i = len(pivots)
        h = next((h for h in range(i, len(system)) if system[h][j]), None)
        if h is None:
            continue
        system[i], system[h] = system[h], system[i]
        div = system[i][j]
        system[i] = row = [Fraction(x, div) for x in system[i]]
        for other in system:
            if other is not row and (a := other[j]):
                other[:] = [x - a * y for x, y in zip(other, row)]
        pivots[j] = row
    if any(any(row) for row in system[len(pivots):]):
        return None
    return pivots


def pack_rows(lines, k):
    size = 1 + k * k // 2
    if not isinstance(lines, list) or len(lines) != size:
        raise ValueError("incorrect row count")
    rows = []
    for line in lines:
        if line is None:
            rows.append(None)
        elif isinstance(line, str) and len(line) == size and set(line) <= set("01"):
            rows.append(int(line[::-1], 2))
        else:
            raise ValueError("expected a binary row or null")
    return rows


def completions(lines, k=14):
    """The degree argument allows checks on other graphs with lambda=1, mu=2."""
    rows = pack_rows(lines, k)
    size = len(rows)
    missing = [i for i, r in enumerate(rows) if r is None]
    known = [i for i, r in enumerate(rows) if r is not None]
    n = len(missing)
    if k == 14 and n > 26:
        raise ValueError("supply at least 73 full rows")
    if not consistent(rows, k):
        return

    if k == 14 and n <= 25:
        result = forced_rows(rows, k)
        if result is not None:
            yield [format(r, f"0{size}b")[::-1] for r in result]
        return

    base = [sum(bit(rows[i], j) << i for i in known) for j in missing]
    degrees = [k - b.bit_count() for b in base]
    if any(d < 0 or d >= n for d in degrees):
        return
    system = [[1] * n + degrees]
    for i in known:
        c = [bit(rows[i], j) for j in missing]
        rhs = [2 - x - (rows[i] & b).bit_count() for x, b in zip(c, base)]
        system.append(c + rhs)
    pivots = eliminate(system, n)
    if pivots is None:
        return
    free = [j for j in range(n) if j not in pivots]
    if (2 * k - 1)**2 * len(free) > 9 * n * (n - 1):
        return
    order = free + list(pivots)

    def extend(step):
        if step == n:
            if consistent(rows, k):
                yield [format(r, f"0{size}b")[::-1] for r in rows]
            return
        i = order[step]
        v = missing[i]
        unassigned = [j for j in free if j != i and rows[missing[j]] is None]
        fixed = {j: bit(rows[missing[j]], v) for j in free if rows[missing[j]] is not None}
        for values in product((0, 1), repeat=len(unassigned)):
            x = {i: 0, **fixed, **dict(zip(unassigned, values))}
            for j, row in pivots.items():
                val = row[n + i] - sum(row[h] * x[h] for h in free)
                if val not in (0, 1):
                    break
                x[j] = int(val)
            else:
                if x[i] or sum(x.values()) != degrees[i]:
                    continue
                r = base[i] + sum(x[j] << missing[j] for j in range(n))
                if any(x[j] != bit(rows[missing[j]], v) or
                       (r & rows[missing[j]]).bit_count() + x[j] != 2
                       for j in order[:step]):
                    continue
                rows[v] = r
                yield from extend(step + 1)
                rows[v] = None

    yield from extend(0)


if __name__ == "__main__":
    for graph in completions(json.load(sys.stdin)):
        print(json.dumps(graph))
