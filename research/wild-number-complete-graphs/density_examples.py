"""Three-team factorizations with no alternating square at the root.

Run python3 -IB density_examples.py. All counts use the given point labels.
"""

from itertools import combinations, product
from math import prod


if not __debug__:
    raise RuntimeError("Please enable assertions")

A = [{0, 2, 4, 7, 9}, {0, 1, 2, 6, 7}, {1, 4, 7, 9, 10}]
X = range(11)


def choices(i, used=()):
    x = len(used)
    if x == 11:
        yield used
        return
    for t in X:
        if (t not in used and (t-x) % 11 in A[i]
                and (-t-x) % 11 not in A[i-1]):
            yield from choices(i, used + (t,))


def matching(i, x, t):
    def pos(j, y):
        return 11*(j % 3) + (y % 11)

    m = [None]*34
    m[33] = pos(i, x)
    m[m[33]] = 33
    for y in X:
        if y != x:
            m[pos(i, y)] = pos(i, 2*x-y)
        a, b = pos(i+1, y), pos(i+2, y+t)
        m[a], m[b] = b, a
    assert all(m[v] != v and m[m[v]] == v for v in range(34))
    return tuple(m)


def compare(a, b):
    assert all(x != y for x, y in zip(a, b))
    assert a[b[33]] != b[a[33]]


def run():
    palettes = []
    for i in range(3):
        teams = set()
        for p in choices(i):
            assert sorted(p) == list(X)
            team = tuple(matching(i, x, p[x]) for x in X)
            for a, b in combinations(team, 2):
                compare(a, b)
            assert team not in teams
            teams.add(team)
        palettes.append(teams)
    sizes = [len(t) for t in palettes]
    assert sizes == [34, 34, 36]
    for s, t in combinations(palettes, 2):
        for a, b in product(set().union(*s), set().union(*t)):
            compare(a, b)
    starts = (9*120982740480000 + 183)//184
    assert starts == 5917634045218
    print(sizes, prod(sizes), "labelled factorizations,", starts, "starts guaranteed")


if __name__ == "__main__":
    run()
