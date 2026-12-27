"""Sanity checks for the exploratory traversal method."""
from collections import Counter
from routes import Map, cycle, test_core


for n in (3, 4, 5, 6, 7):
    count = 0
    for base in cycle(n):
        base.audit()
        count += 1
    print("labeled oriented rotation maps of C%d:" % n, count, flush=True)
    assert bool(count) == (n != 4)


def path_core():
    yield Map([[(0, 10, 0), (10, 1, 1), (1, 10, 1), (10, 0, 0)]])


def longer_path():
    root = Map([[(10, 11, 0), (11, 10, 0)]])
    for line in root.attach(11, 12, 1, (0,)):
        for fork in line.attach(10, 2, 2, (0,)):
            yield from fork.attach(12, 3, 3, (1,))


# Cutting away a block from one long even cycle leaves a path.
# For inputs containing only a path there must be a surviving completion.
for n, gen in [(0, path_core), (2, longer_path)]:
    stats = Counter()
    assert any(test_core(g.audit(), n, stats, True) for g in gen())
    print("retained path with %d edges:" % (n+2), dict(stats), flush=True)
