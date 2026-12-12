"""One-list decoder for 74 or more full rows of a putative srg(99,14,1,2)."""

import json
import sys
from itertools import product

from rows import bit, consistent, eliminate, pack_rows


def system(rows, sites):
    known = [i for i, r in enumerate(rows) if r is not None]
    base = [sum(bit(rows[i], j) << i for i in known) for j in sites]
    eq = [[1]*len(sites) + [14-b.bit_count() for b in base]]
    for i in known:
        c = [bit(rows[i], j) for j in sites]
        eq.append(c + [2-a-(rows[i] & b).bit_count() for a, b in zip(c, base)])
    return base, eq


def defaults(eq, n):
    """Recover both rational blocks by prescribing the action on the kernel."""
    pivots = eliminate([row.copy() for row in eq], n)
    if pivots is None:
        return
    basis = []
    for j in range(n):
        if j not in pivots:
            basis.append([-pivots[i][j] if i in pivots else int(i == j) for i in range(n)])
    for sign, eigenvalue in [(1, 3), (-1, -4)]:
        full = [row.copy() for row in pivots.values()]
        full.extend(w+[eigenvalue*a for a in w] for w in basis)
        p = eliminate(full, n)
        block = [p[i][n:] for i in range(n)]
        rank = sign*sum(block[i][i] for i in range(n))/7
        yield rank, sign, block


def singleton(eq, j, n):
    """Force coordinate j to zero before choosing at most five free bits."""
    a = [row[:n]+[row[n+j]] for row in eq]
    a.append([int(i == j) for i in range(n)]+[0])
    pivots = eliminate(a, n)
    if pivots is None or n-len(pivots) > 5:
        return None
    free = [i for i in range(n) if i not in pivots]
    found = None
    for values in product((0, 1), repeat=len(free)):
        x = dict(zip(free, values))
        for i, row in pivots.items():
            x[i] = row[-1] - sum(row[h]*x[h] for h in free)
        if all(v in (0, 1) for v in x.values()):
            if found is not None:
                return None
            found = [int(x[i]) for i in range(n)]
    return found


def signs(block, sign):
    """Recover rank-one corrections using squared products only."""
    d = [sign*row[i] for i, row in enumerate(block)]
    n = len(d)
    fixed = [[0]*n for _ in d]
    free = []
    links = [[] for _ in d]
    for i in range(n):
        for j in range(i):
            c = block[i][j]
            bits = [a for a in (0, 1) if (c-a)**2 == d[i]*d[j]]
            if not bits:
                return
            if len(bits) == 1:
                fixed[i][j] = fixed[j][i] = bits[0]
                value = 1 if sign*(c-bits[0]) > 0 else -1
                links[i].append((j, value))
                links[j].append((i, value))
            else:
                free.append((i, j))

    label = [0]*n
    components = []
    for root in range(n):
        if label[root]:
            continue
        component = [root]
        components.append(component)
        if len(components) > 2:
            return
        label[root] = 1
        for i in component:
            for j, v in links[i]:
                if label[j] and label[j] != label[i]*v:
                    return
                if not label[j]:
                    label[j] = label[i]*v
                    component.append(j)
    for trial in range(len(components)):
        if trial:
            for i in components[1]:
                label[i] *= -1
        candidate = [row.copy() for row in fixed]
        for i, j in free:
            candidate[i][j] = candidate[j][i] = int(sign*label[i]*label[j] < 0)
        yield candidate


def spectral(lines):
    rows = pack_rows(lines, 14)
    if rows.count(None) > 25:
        raise ValueError("supply at least 74 rows")
    tried = False
    while consistent(rows, 14):
        sites = [i for i, r in enumerate(rows) if r is None]
        n = len(sites)
        if n == 0:
            return [format(r, "099b")[::-1] for r in rows]
        base, eq = system(rows, sites)
        choices = sorted(defaults(eq, n))
        if not choices or any(q < 0 or q.denominator != 1 for q, _, _ in choices):
            return None
        q, sign, block = choices[0]
        if q > (0 if n <= 14 else 1 if n <= 20 else 2):
            return None
        if q == 2 and choices[1][0] > 4:
            return None
        if any(sign*row[i] < 0 for i, row in enumerate(block)):
            return None

        def packed(i, row):
            return base[i] | sum(int(x) << j for j, x in zip(sites, row))

        fixed = [i for i in range(n) if block[i][i] == 0]
        if fixed:
            for i in fixed:
                if any(x not in (0, 1) for x in block[i]):
                    return None
                rows[sites[i]] = packed(i, block[i])
            continue
        if q == 1:
            for candidate in signs(block, sign):
                for i, row in enumerate(candidate):
                    rows[sites[i]] = packed(i, row)
                if consistent(rows, 14):
                    return [format(r, "099b")[::-1] for r in rows]
            return None
        if tried or q != 2:
            return None
        tried = True
        j = max(range(n), key=lambda i: base[i].bit_count())
        x = singleton(eq, j, n)
        if x is None:
            return None
        rows[sites[j]] = packed(j, x)
    return None


if __name__ == "__main__":
    answer = spectral(json.load(sys.stdin))
    if answer is not None:
        print(json.dumps(answer))
