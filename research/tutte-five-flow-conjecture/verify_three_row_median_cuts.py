"""Check median intervals against labeled physical slots and common transitions."""

from itertools import product
from statistics import median

from verify_eighteen_terminal_windings import pairings


def edge_interval(values):
    p, q, r = sorted(x - 1 for x in values)
    total = p + q + r
    return 1 + max(0, q + r - 3, (total - 2) // 2), 1 + min(3, p + q, total // 2)


def check_slots():
    for values in product(range(1, 5), repeat=3):
        choices = [[m for m in range(8) if m.bit_count() == x - 1] for x in values]
        actual = {1 + ((a & b) | (b & c) | (a & c)).bit_count()
                  for a, b, c in product(*choices)}
        lo, hi = edge_interval(values)
        assert actual == set(range(lo, hi + 1))
        odd = [2*x - 5 for x in values]
        options = {sum(odd) - 2*(2*d - 5) for d in actual}
        assert all((t - odd[0]*odd[1]*odd[2]) % 4 == 0 for t in options)
        assert len(options) == 1 + (sum(abs(x) == 1 for x in odd) >= 2)


def check_private_products():
    private = ((1, -1, 0), (0, 1, -1), (-2, 0, 2))
    admissible = set()
    for x, y in product(range(5), repeat=2):
        terminal = (x, y, (-x-y) % 5)
        if all(terminal):
            continue
        for signs in product((-1, 1), repeat=3):
            a, b, c = signs
            # Twice the signed majority has the same zero coordinates.
            majority = [(a*u + b*v + c*w - a*b*c*j) % 5
                        for (u, v, w), j in zip(zip(*private), terminal)]
            if all(majority):
                break
        else:
            admissible.add(terminal)
    assert admissible == {(1, 0, 4), (3, 0, 2)}
    for boundary in admissible:
        for first, last in product(range(3), repeat=2):
            if first != last:
                shifted = list(boundary)
                shifted[first] = (shifted[first] + 4) % 5
                shifted[last] = (shifted[last] - 4) % 5
                assert tuple(shifted) not in admissible


def check_local_scales():
    stars = [r for r in product(range(1, 5), repeat=3) if sum(r) % 5 == 0]

    def works(rows):
        low, high = zip(*(edge_interval(col) for col in zip(*rows)))
        return sum(low) <= median(map(sum, rows)) <= sum(high)

    counts = [0, 0, 0]
    for rows in product(stars, repeat=3):
        doubled = [tuple(2*x % 5 for x in row) for row in rows]
        counts[int(works(rows)) + int(works(doubled))] += 1
    assert counts[0] == 0
    return counts


# Delete vertex 0 from the triangular prism, leaving adjacent ordinary sites 4 and 5.
EDGES = ((1, 2), (3, 4), (3, 5), (4, 5), (1, 4), (2, 5))


def divergence(row):
    result = [0]*6
    for (u, v), x in zip(EDGES, row):
        result[u] += x
        result[v] -= x
    return result


def joint_outputs(base, row_index):
    arcs = []
    for i, ((u, v), x) in enumerate(zip(EDGES, base)):
        arcs.extend([(u, v, i, 1)]*(4-x))
        arcs.extend([(v, u, i, -1)]*(x-1))
    local = []
    for site in (4, 5):
        entering = [i for i, arc in enumerate(arcs) if arc[1] == site]
        leaving = [i for i, arc in enumerate(arcs) if arc[0] == site]
        minority, majority = sorted((entering, leaving), key=len)
        local.append(list(pairings(minority, majority)))

    partners = [0]*len(row_index)
    for first, second in product(*local):
        pieces = [{i} for i in range(len(arcs))]
        for group in first + second:
            touching = [piece for piece in pieces if piece.intersection(group)]
            for piece in touching:
                pieces.remove(piece)
            pieces.append(set.union(*touching))
        outputs = {base}
        for piece in pieces:
            delta = [0]*len(EDGES)
            for i in piece:
                _, _, e, direction = arcs[i]
                delta[e] += direction
            outputs |= {tuple(x+y for x, y in zip(row, delta)) for row in outputs}
        indices = [row_index[r] for r in outputs]
        mask = sum(1 << i for i in indices)
        for i in indices:
            partners[i] |= mask
    return partners


def check_physical():
    rows = []
    divs = []
    for row in product(range(1, 5), repeat=len(EDGES)):
        div = divergence(row)
        if div[4] % 5 == div[5] % 5 == 0:
            rows.append(row)
            divs.append(div)
    row_index = {r: i for i, r in enumerate(rows)}
    tested = []
    for number_nonzero in (0, 2):
        i = next(i for i, d in enumerate(divs) if sum(d[v] % 5 != 0 for v in (1, 2, 3)) == number_nonzero)
        partners = joint_outputs(rows[i], row_index)
        compatible = 0
        for j, b in enumerate(rows):
            for k, c in enumerate(rows):
                edge_bounds = [edge_interval(s) for s in zip(rows[i], b, c)]
                need = {v: median((divs[i][v], divs[j][v], divs[k][v])) for v in (4, 5)}
                ok = True
                for shore in ({4}, {5}, {4, 5}):
                    low = high = 0
                    for (u, v), (l, h) in zip(EDGES, edge_bounds):
                        if u in shore and v not in shore:
                            low += l
                            high += h
                        if v in shore and u not in shore:
                            low -= h
                            high -= l
                    ok &= low <= sum(need[v] for v in shore) <= high
                assert ok == bool(1 << k & partners[j])
                compatible += ok
        tested.append((len(rows)**2, compatible))
    return tested


if __name__ == "__main__":
    check_slots()
    print("All 64 three-slot intervals and product residues verified.")
    check_private_products()
    print("All 25 product boundaries tested; neither exceptional boundary admits a unit path.")
    print("Ordinary stars passing zero, one, or both scales:", check_local_scales())
    print("Ordered row pairs and compatible pairs at two physical baselines:", check_physical())
