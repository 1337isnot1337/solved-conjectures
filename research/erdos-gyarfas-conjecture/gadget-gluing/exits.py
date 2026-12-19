"""Check the path implications in EXITS.md by direct enumeration. Python 3.12+."""
from itertools import product


def verify(s, k, i, j, b):
    # Positions 0,2,...,2s are X. Add a b-edge path from 2i-1 to j.
    # j=2s+2 denotes an extra vertex of X, used only for b=1.
    y = 2 * i - 1
    end = 2 * s
    paths = [list(range(end + 1)), [y, *range(end + 3, end + 2 + b), j]]
    adj = {}
    for path in paths:
        for a, z in zip(path, path[1:]):
            adj.setdefault(a, set()).add(z)
            adj.setdefault(z, set()).add(a)

    # Each path between X vertices of length 2k equates their labels.
    terminals = set(range(0, end + 1, 2))
    if j > end:
        terminals.add(j)
    component = {v: v for v in terminals}

    def root(x):
        while component[x] != x:
            x = component[x]
        return x

    def visit(start, now, seen, left):
        if left == 0:
            if now in terminals:
                component[root(start)] = root(now)
            return
        for z in adj[now] - seen:
            visit(start, z, seen | {z}, left - 1)

    for x in terminals:
        visit(x, x, {x}, 2 * k)
    assert root(y - 1) == root(y + 1), (s, k, i, j, b)


def check(k):
    s = 5 * k - 5
    contacts = returns = 0
    for i in range(2 * k - 1, s - 2 * k + 3):
        y = 2 * i - 1
        for j in range(0, 2 * s + 3, 2):
            if abs(j - y) != 1:
                verify(s, k, i, j, 1)
                contacts += 1
        for j in range(2 * s + 1):
            if abs(j - y) <= 1:
                continue
            for b in range(2, 2 * k):
                if (j - y - b) % 2 == 0:
                    verify(s, k, i, j, b)
                    returns += 1
    print("k", k, "third contacts", contacts, "longer returns", returns)


def depths():
    # All cyclic depth increments +/- 1 with a marked rise. Translating
    # depths adds the same even constant to each reported cycle length.
    count = 0
    for n in range(4, 17, 2):
        for steps in product((-1, 1), repeat=n - 1):
            if sum(steps) != -1:
                continue
            d = [n, n + 1]
            for step in steps:
                d.append(d[-1] + step)
            assert d[-1] == d[0]
            # Keep lengths available whichever of the two starts differs
            # in label from the target. At the ends there is just one start.
            lengths = set()
            for j in range(1, n + 1):
                choices = {d[start] + j - start + d[j]
                           for start in (0, 1) if 0 < j - start < n}
                assert len(choices) == 1
                lengths |= choices
            assert lengths == set(range(2 * n + 2, 3 * n + 1, 2))
            count += 1
    print("cyclic depth words", count)


if __name__ == "__main__":
    for target in range(2, 7):
        check(target)
    depths()
