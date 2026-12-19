"""End-to-end examples and optional exhaustive tests for tournament.py."""

import argparse
from itertools import combinations, product

from tournament import construct, count, local_order, reduce_pair, repair, score, start


def slacks(rows, colors):
    assert len(colors) == len(rows) and set(colors) <= {0, 1, 2}
    result = []
    for i, bits in enumerate(rows):
        wins = [colors[j] for j in range(len(rows)) if (bits >> j) & 1]
        result.append(len(wins) // 2 - wins.count(colors[i]))
    return result


def test_outside():
    # The three violations and one tight vertex cannot repair this on their own.
    rows = [158, 1828, 1216, 662, 1190, 589, 1051, 354, 125, 469, 937]
    old = [0, 1, 2, 0, 0, 1, 2, 0, 1, 1, 2]
    assert slacks(rows, old) == [-1, -1, -1, 0, 1, 1, 1, 2, 2, 2, 3]
    assert score(rows, old) == 17
    for prefix in product(range(3), repeat=4):
        assert min(slacks(rows, list(prefix) + old[4:])) < 0
    new = repair(rows, old)
    assert min(slacks(rows, new)) >= 0
    assert sum(i != j for i, j in zip(old, new)) <= 4
    print("Outside repair", old, "to", new)


def test_expectation():
    # Recompute the conditional score by listing all completions at each step.
    rows = [5368, 2309, 1385, 5474, 5934, 2882, 4882, 5246, 2177, 4495, 2914, 733, 3366]
    order = local_order(rows, promote_21=False)
    trace = []
    colors = start(rows, trace)
    assert slacks(rows, colors).count(-1) == 1 and score(rows, colors) == 5
    assert min(slacks(rows, construct(rows))) >= 0
    blocks = (len(order) + 2) // 3
    assert len(trace) == blocks + 1
    for done, pair in enumerate(trace):
        total = 0
        for shifts in product(range(3), repeat=blocks - done):
            test = colors.copy()
            for pos in range(3 * done, len(rows)):
                test[order[pos]] = (pos + shifts[pos // 3 - done]) % 3
            total += score(rows, test)
        assert pair == (total, 3 ** (blocks - done))
    print("Conditional scores", trace)


def test_lifts():
    rows = [
        0,
        1073741817,
        1073709043,
        536805365,
        973111265,
        973144001,
        973209473,
        1006894849,
        1007156737,
        772799489,
        773847041,
        910159873,
        645914625,
        1056948225,
        536838145,
        536805397,
        536739897,
        1073479793,
        1073217777,
        1072693745,
        1071645681,
        1069549553,
        1065357297,
        1056972785,
        1040203761,
        1006633345,
        939524209,
        805312513,
        536876545,
        114697,
    ]
    smaller = rows
    steps = []
    while True:
        reduction = reduce_pair(smaller)
        if reduction is None:
            break
        smaller, (old, _, x, _, types) = reduction
        steps.append((count(old[x]), None if types is None else types.count(2)))
    assert steps == [(0, None), (1, None), (2, None), (3, 2), (3, 1), (3, 0)]
    assert min(slacks(rows, construct(rows))) >= 0
    print("Composed reductions", steps)


def through(limit):
    total = 0
    for n in range(limit + 1):
        pairs = list(combinations(range(n), 2))
        for orientation in range(1 << len(pairs)):
            rows = [0] * n
            for j, (x, y) in enumerate(pairs):
                if (orientation >> j) & 1:
                    x, y = y, x
                rows[x] |= 1 << y
            assert all(t >= 0 for t in slacks(rows, construct(rows)))
            total += 1
        print("Through order", n, "labelled tournaments", total, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=5, choices=range(8))
    args = parser.parse_args()
    test_lifts()
    test_expectation()
    test_outside()
    through(args.through)
