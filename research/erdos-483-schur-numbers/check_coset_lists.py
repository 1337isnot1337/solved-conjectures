"""Check the layer costs in every full flag of the cubic-coset example."""

from functools import cache
from itertools import product
from pathlib import Path
from runpy import run_path


def subspaces():
    spaces = {frozenset({0})}
    for d in range(4):
        for a in [s for s in spaces if len(s) == 1 << d]:
            for x in set(range(16)) - a:
                spaces.add(a | {x ^ y for y in a})
    return spaces


SPACES = subspaces()
COLOUR = run_path(str(Path(__file__).with_name("check_group_transfer.py")))["cubic_cosets"]()
CLASSES = [{sum(v << j for j, v in enumerate(x))
            for x in product(range(2), repeat=4) if any(x) and COLOUR(x) == i}
           for i in range(3)]


def flags(v):
    if len(v) == 1:
        yield [v]
    else:
        for h in SPACES:
            if h < v and 2 * len(h) == len(v):
                for prefix in flags(h):
                    yield prefix + [v]


@cache
def costs(h, v):
    result = []
    for colour in CLASSES:
        layer = (v - h) & colour
        old = h & colour
        # For each permissible direction use the least point as coset name.
        count = min(len({min(x ^ y for y in k) for x in layer})
                    for k in SPACES if k <= h and k.isdisjoint(old))
        if len(v) == 16:
            assert (len(layer), count) in {(2, 1), (4, 2)}
        result.append(count.bit_length())
    return result


def check():
    assert len(SPACES) == 67
    full = frozenset(range(16))
    assert set.union(*CLASSES) == full - {0}
    assert all(len(a) == 5 and not {x ^ y for x in a for y in a} & a for a in CLASSES)
    largest = {}
    for mask in product([False, True], repeat=3):
        covered = {x for i, a in enumerate(CLASSES) if mask[i] for x in a}
        largest[mask] = max(len(s).bit_length() - 1 for s in SPACES if not s & covered)

    total = cases = 0
    for flag in flags(full):
        total += 1
        ranks = list(map(max, zip(*(costs(h, v) for h, v in zip(flag, flag[1:])))))
        assert sorted(ranks) == [1, 1, 2]
        for mask, free in largest.items():
            budget = sum(r for r, take in zip(ranks, mask) if take)
            assert 4 <= budget + (budget + 1) * free
            cases += 1
    assert total == 315
    print(f"{len(SPACES)} subspaces, {total} flags, {cases} choices of controlled colours")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check()
