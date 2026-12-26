"""Compare the recursive piece law with direct labelled ternary flows."""

from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product


def all_supported_flows(edges):
    rows = defaultdict(list)
    for word in product((-1, 0, 1), repeat=len(edges)):
        divergence = defaultdict(int)
        mask = 0
        for i, ((a, b), sign) in enumerate(zip(edges, word)):
            divergence[a] += sign
            divergence[b] -= sign
            if sign:
                mask |= 1 << i
        if all(x % 3 == 0 for x in divergence.values()):
            rows[mask].append(word)
    return rows


def proper_subsets(mask):
    subset = (mask - 1) & mask
    while subset:
        yield subset
        subset = (subset - 1) & mask


def incidence_rank(edges, mask):
    component = {x: x for pair in edges for x in pair}
    rank = 0
    for i, (a, b) in enumerate(edges):
        if mask & (1 << i) and component[a] != component[b]:
            old, new = component[a], component[b]
            component = {x: new if c == old else c for x, c in component.items()}
            rank += 1
    return rank


def test_split(edges, width):
    # Root 0 has all incidences oriented out; its split bank is a literal set.
    ports = [i for i, (a, b) in enumerate(edges) if a == 0]
    assert all(b != 0 for a, b in edges) and len(ports) == 2 * width
    rows = all_supported_flows(edges)
    full = (1 << len(edges)) - 1
    pieces = [mask for mask, records in rows.items() if len(records) == 2]
    for mask in pieces:
        for subset in proper_subsets(mask):
            assert subset.bit_count() <= 2 * incidence_rank(edges, subset)

    good, bad = 0, 0
    for bank in combinations(ports, width):
        def charge(word):
            return sum(word[i] for i in bank) % 3

        # Character expectation of the random number of charged pieces.
        @cache
        def character(mask):
            count = len(rows[mask])
            if count == 2:
                return Fraction(-1, 2) if charge(rows[mask][0]) else Fraction(1)
            weight = Fraction(0)
            normalization = 0
            for a in proper_subsets(mask):
                b = mask ^ a
                ordered_rows = len(rows.get(a, ())) * len(rows.get(b, ()))
                if ordered_rows:
                    normalization += ordered_rows
                    weight += ordered_rows * character(a) * character(b)
            assert normalization == count * (count - 2)
            return weight / normalization

        direct = sum(bool(charge(w)) for w in rows[full])
        predicted = len(rows[full]) * Fraction(2, 3) * (1 - character(full))
        assert predicted == direct
        active = [a for a in pieces if charge(rows[a][0]) and rows.get(full ^ a)]
        assert bool(direct) == bool(active)
        assert all(direct >= len(rows[full ^ a]) for a in active)
        if direct:
            good += 1
        else:
            bad += 1
            for a in pieces:
                if rows.get(full ^ a):
                    assert sum(rows[a][0][i] for i in bank) == 0
    return len(pieces), good, bad


def test_four_edge_obstructions(edges):
    by_support = all_supported_flows(edges)
    rows = {w for records in by_support.values() for w in records}
    m = len(edges)

    @cache
    def pieces(word):
        mask = sum(1 << i for i, value in enumerate(word) if value)
        if mask == 0:
            return ()
        if len(by_support[mask]) == 2:
            return (mask,)
        for subset in proper_subsets(mask):
            part = tuple(value if subset & (1 << i) else 0 for i, value in enumerate(word))
            if part in rows:
                rest = tuple(a - b for a, b in zip(word, part))
                return pieces(part) + pieces(rest)
        raise AssertionError("no conformal proper split")

    checks = [0, 0]
    for x in rows:
        for y in rows:
            if any(a == b == 0 for a, b in zip(x, y)):
                continue
            c = tuple((a + b + 1) % 3 - 1 for a, b in zip(x, y))
            d = tuple((a - b + 1) % 3 - 1 for a, b in zip(x, y))
            cp, dp = pieces(c), pieces(d)
            marked = 0
            for group in cp:
                if any(group & (1 << i) and d[i] == 0 for i in range(m)):
                    marked |= group
            conflict = any(
                any(marked & group & (1 << i) and x[i] == 0 for i in range(m))
                and any(marked & group & (1 << i) and y[i] == 0 for i in range(m))
                for group in dp
            )
            c_owner = [next((j for j, group in enumerate(cp) if group & (1 << i)), 0)
                       for i in range(m)]
            d_owner = [next((j + len(cp) for j, group in enumerate(dp) if group & (1 << i)), 0)
                       for i in range(m)]
            success = False
            for switches in product((-1, 1), repeat=len(cp) + len(dp)):
                if all((x[i] + y[i] + c[i] * switches[c_owner[i]]
                        + d[i] * switches[d_owner[i]]) % 3 for i in range(m)):
                    success = True
                    break
            assert success != conflict
            # Free a third layer. Compare each literal sign choice, not just existence.
            ap = pieces(x)
            a_owner = [next((j + len(cp) + len(dp) for j, group in enumerate(ap)
                             if group & (1 << i)), 0) for i in range(m)]
            for switches in product((-1, 1), repeat=len(cp) + len(dp) + len(ap)):
                for i in range(m):
                    ac, cc, dc = (switches[j] for j in (a_owner[i], c_owner[i], d_owner[i]))
                    literal = (x[i] * ac + y[i] + c[i] * cc + d[i] * dc) % 3 != 0
                    if not x[i]:
                        ordered = cc <= dc
                    elif not c[i]:
                        ordered = dc <= ac
                    elif not d[i]:
                        ordered = ac <= cc
                    else:
                        ordered = not (ac == cc == dc)
                    assert literal == ordered
            checks[success] += 1
    return checks


if __name__ == "__main__":
    # Contraction of an edge of K4 gives the first graph, including a failed split.
    systems = [[(0, 1), (0, 1), (0, 2), (0, 2), (1, 2)],
               [(0, 1)] * 4 + [(0, 2)] * 4,
               [(0, 1)] * 4 + [(0, 2)] * 4 + [(1, 2)]]
    totals = [test_split(graph, width) for graph, width in zip(systems, (2, 4, 4))]
    print("Terminal pieces by graph:", [p for p, _, _ in totals])
    print("Exactly checked split banks:", sum(g + b for _, g, b in totals))
    print("Positive and zero original counts:",
          sum(g for _, g, _ in totals), sum(b for _, _, b in totals))

    for graph in (list(combinations(range(4), 2)), [(0, 1)] * 5):
        failed, passed = test_four_edge_obstructions(graph)
        print(f"Two-coordinate circulations on {len(graph)} edges: "
              f"{failed} certified obstructions, {passed} successful sign choices")
