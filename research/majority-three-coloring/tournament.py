"""Construct a majority three-coloring of a finite tournament.

Pass construct(rows) a list of outgoing bit masks in vertex order.
Bit j of rows[i] means i beats j. Colors are 0, 1 and 2.
See TOURNAMENT.md for the proof. Python 3.8+, standard library only.
"""

from itertools import product

from check_pair import find_flips, lifts
from check_score import mass
from construct_one import count, local_order, tails

COLORS = range(3)


def groups(colors):
    members = [0, 0, 0]
    for v, col in enumerate(colors):
        members[col] |= 1 << v
    return members


def valid(rows, colors):
    if len(colors) != len(rows) or any(col not in COLORS for col in colors):
        return False
    members = groups(colors)
    return all(
        2 * count(row & members[col]) <= count(row) for row, col in zip(rows, colors)
    )


def score(rows, colors):
    members = groups(colors)
    total = 0
    for row, col in zip(rows, colors):
        k = count(row) // 2
        wins = [count(row & mask) for mask in members]
        slack = k - wins[col]
        if slack < 0:
            total += 5 if slack == -1 else 8
        elif slack == 0 or (slack == 1 and max(wins) == k + 2):
            total += 2
    return total


def start(rows, trace=None):
    """Reduced instance only. Choose a cyclic shift in each consecutive triple."""
    n = len(rows)
    degree = list(map(count, rows))
    assert min(degree) >= 3 and degree.count(3) <= 1
    order = local_order(rows, promote_21=False)
    triples = [order[j : j + 3] for j in range(0, n, 3)]
    colors = [None] * n
    members = [0, 0, 0]
    remaining = [[0] * 4 for _ in rows]
    own = [[] for _ in rows]
    for triple in triples:
        mask = sum(1 << v for v in triple)
        for v, row in enumerate(rows):
            if v not in triple:
                remaining[v][count(row & mask)] += 1
            else:
                # Offsets of internal wins from the source in the cyclic order.
                own[v] = [
                    (i - triple.index(v)) % 3
                    for i, u in enumerate(triple)
                    if (row >> u) & 1
                ]

    def numerator(pending):
        # The common denominator is 3**pending. For an unexposed
        # source, its own color determines its whole triple.
        total = 0
        for v, row in enumerate(rows):
            _, a, b, f = remaining[v]
            unknown = colors[v] is None
            factor = pending - a - b - int(unknown)
            assert factor >= 0
            known = [count(row & mask) for mask in members]
            for col in COLORS if unknown else (colors[v],):
                fixed = known.copy()
                if unknown:
                    for offset in own[v]:
                        fixed[(col + offset) % 3] += 1
                unused = sum(fixed[i] == 0 for i in COLORS if i != col)
                total += 3**factor * mass(
                    degree[v], a, b, f, fixed[col], unused, tails(a, b)
                )
        return total

    def apply(triple, shift):
        for j, v in enumerate(triple):
            colors[v] = (j + shift) % 3
            members[colors[v]] |= 1 << v

    value = numerator(len(triples))
    assert value < 19 * 3 ** len(triples)
    if trace is not None:
        trace.append((value, 3 ** len(triples)))
    for i, triple in enumerate(triples):
        pending = len(triples) - i - 1
        mask = sum(1 << v for v in triple)
        for v, row in enumerate(rows):
            if v not in triple:
                remaining[v][count(row & mask)] -= 1
        options = []
        for shift in COLORS:
            apply(triple, shift)
            options.append(numerator(pending))
            for j in COLORS:
                members[j] &= ~mask
        assert sum(options) == value
        value = min(options)
        apply(triple, options.index(value))
        if trace is not None:
            trace.append((value, 3**pending))
    assert score(rows, colors) == value <= 18
    return colors


def repair(rows, colors):
    """Try the core first, then include one possible outside blocker."""
    members = groups(colors)
    slack = [
        count(row) // 2 - count(row & members[col]) for row, col in zip(rows, colors)
    ]
    if min(slack, default=0) >= 0:
        return colors
    core = [
        v
        for v, t in enumerate(slack)
        if t <= 0
        or (
            t == 1
            and max(count(rows[v] & mask) for mask in members)
            == count(rows[v]) // 2 + 2
        )
    ]
    assert score(rows, colors) <= 18 and len(core) <= 7
    for w in [None] + [v for v, t in enumerate(slack) if t == 1 and v not in core]:
        area = core if w is None else core + [w]
        for assignment in product(COLORS, repeat=len(area)):
            if sum(colors[v] != j for v, j in zip(area, assignment)) > 4:
                continue
            candidate = colors.copy()
            for v, j in zip(area, assignment):
                candidate[v] = j
            if valid(rows, candidate):
                return candidate
    raise AssertionError("Repair lemma failed")


def reduce_pair(rows):
    """Return a smaller tournament and the data needed to undo this step."""
    degree = list(map(count, rows))
    x = degree.index(min(degree))
    types = None
    if degree[x] <= 2:
        wins = [v for v in range(len(rows)) if (rows[x] >> v) & 1]
        y = wins[0] if wins else int(x == 0)
        if len(wins) == 2 and (rows[wins[1]] >> y) & 1:
            y = wins[1]
        keep = [v for v in range(len(rows)) if v not in (x, y)]
    elif degree.count(3) >= 2:
        y = degree.index(3, x + 1)
        if (rows[y] >> x) & 1:
            x, y = y, x

        # 0 beats x alone, 1 beats y alone, 2 loses to both, 3 beats both.
        def kind(v):
            return (2, 0, 1, 3)[((rows[v] >> x) & 1) + 2 * ((rows[v] >> y) & 1)]

        keep = sorted((v for v in range(len(rows)) if v not in (x, y)), key=kind)
        types = tuple(kind(v) for v in keep if kind(v) < 3)
    else:
        return None
    smaller = [sum(((rows[u] >> v) & 1) << j for j, v in enumerate(keep)) for u in keep]
    if types is None:
        # The proxy comes last. Only vertices that beat x but not y beat it.
        proxy = 0
        for j, v in enumerate(keep):
            if (rows[v] >> x) & 1 and not (rows[v] >> y) & 1:
                smaller[j] |= 1 << len(keep)
            else:
                proxy |= 1 << j
        smaller.append(proxy)
    else:
        region = range(len(types))
        edges = {(i, j) for i in region for j in region if (smaller[i] >> j) & 1}
        for i, j in find_flips(types, edges):
            smaller[i] ^= 1 << j
            smaller[j] ^= 1 << i
    return smaller, (rows, keep, x, y, types)


def lift(step, previous):
    rows, keep, x, y, types = step
    colors = [None] * len(rows)
    for v, col in zip(keep, previous):
        colors[v] = col
    if types is None:
        colors[x] = previous[-1]
        for col in COLORS:
            colors[y] = col
            if col != colors[x] and valid(rows, colors):
                return colors
    else:
        for new in lifts(types, previous[: len(types)]):
            colors[x], colors[y] = new[-2:]
            for v, col in zip(keep, new[:-2]):
                colors[v] = col
            if valid(rows, colors):
                return colors
    raise AssertionError("Pair reduction failed")


def construct(rows):
    rows = list(rows)
    for v, row in enumerate(rows):
        if not 0 <= row < 2 ** len(rows) or (row >> v) & 1:
            raise ValueError("Invalid row or loop")
        if any(((row >> u) & 1) == ((rows[u] >> v) & 1) for u in range(v)):
            raise ValueError("Expected exactly one arc on each pair")
    stack = []
    while len(rows) >= 2:
        reduction = reduce_pair(rows)
        if reduction is None:
            break
        rows, step = reduction
        stack.append(step)
    colors = [0] * len(rows) if len(rows) < 2 else repair(rows, start(rows))
    while stack:
        step = stack.pop()
        colors = lift(step, colors)
        rows = step[0]
    assert valid(rows, colors)
    return colors


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("row", nargs="*", type=int, help="outgoing bit mask")
    args = parser.parse_args()
    try:
        print("Colors", *construct(args.row))
    except ValueError as error:
        parser.error(str(error))
