"""Exhaustive small-cycle stress checks for the run and mark arguments."""
from collections import Counter
from itertools import permutations, product

STATES = [(i, j) for i, j in permutations(range(5), 2) if max(i, j) >= 2]
stats = Counter()


def demands(word):
    return Counter(tuple(sorted((a[1], b[0]))) for a, b in zip(word[-1:] + word[:-1], word)
                   if a[1] != b[0])


def z_value(word):
    return sum(int(a[1] == b[0] >= 2) - int({a[1], b[0]} == {0, 1})
               for a, b in zip(word[-1:] + word[:-1], word))


def cost(old, new):
    x, y = demands(old), demands(new)
    return sum(abs(x[k] - y[k]) for k in x.keys() | y.keys())


def check(word):
    word = list(word)
    n = len(word)
    z = z_value(word)

    def move(i, side):
        return (i + (1 if side else -1)) % n

    def walk(i, side):
        # Start at the indicated apex incidence and travel away from it.
        new = word.copy()
        while True:
            new[i] = word[i][::-1]
            j = move(i, 1 - side)
            if word[j][side] != 1 - word[i][side]:
                return new, word[i][1 - side] == word[j][side]
            i = j

    blocked = set()
    m = set()
    exceptions = []
    no_gain = True
    for i in range(n):
        u, v = word[i-1][1], word[i][0]
        if u == v:
            m.update(j for j in ((i-1) % n, i) if min(word[j]) >= 2)
        if max(min(word[i-1]), min(word[i])) >= 2 and set(word[i-1]) & set(word[i]):
            exceptions.append(i)
        for j, side in ((i, 0), ((i-1) % n, 1)):
            x, y = word[j][side], word[move(j, side)][1 - side]
            if x >= 2 or 1 - x in word[move(j, side)] and y != 1 - x:
                continue
            new, stuck = walk(j, side)
            stats["reversals"] += 1
            assert cost(word, new) <= 6
            if x == 1 - y:
                if not stuck:
                    assert z_value(new) > z
                    no_gain = False
            elif stuck:
                blocked.add((j, side))
    if no_gain:
        assert len(blocked) + len(m) <= 2 * z
        if len(exceptions) > 4 * z:
            # Some exception admits a local loop gain.
            found = False
            for i in exceptions:
                j = (i-1) % n
                if i in m or j in m:
                    continue
                h = max(set(word[i]) & set(word[j]))
                assert h >= 2
                if (i, 0) in blocked or (j, 1) in blocked:
                    continue
                new = word.copy()
                for a, side in ((i, 0), (j, 1)):
                    if word[a][side] < 2:
                        new, stuck = walk(a, side)
                        assert not stuck
                for a, side in ((i, 0), (j, 1)):
                    if new[a][side] != h:
                        new[a] = new[a][::-1]
                assert z_value(new) > z and cost(word, new) <= 14
                found = True
                stats["loop gains"] += 1
                break
            assert found
    # Try forcing each mark with an unblocked second contact.
    for i, cell in enumerate(word):
        if min(cell) < 2:
            continue
        h = 9 - sum(cell)
        if any(h not in word[j] or min(word[j]) >= 2 for j in ((i-1) % n, (i+1) % n)):
            continue
        for side in range(2):
            a, b = move(i, side), move(i, 1 - side)
            if (b, side) in blocked:
                continue
            new = word.copy()
            if word[b][side] < 2:
                new, stuck = walk(b, side)
                assert not stuck
            if new[a][1 - side] == h:
                new[a] = new[a][::-1]
            assert new[a][1 - side] < 2 and new[b][side] == h
            for new[i] in (cell, cell[::-1]):
                assert z_value(new) >= z and cost(word, new) <= 14
                stats["forced marks"] += 1
    stats["words"] += 1


if __name__ == "__main__":
    assert __debug__
    # Choose a spoke as the first letter if possible. Reverse traversal
    # and relabel hubs so it is (0,2). Use (2,3) for all-triangle cycles.
    for length in range(2, 6):
        for start in ((0, 2), (2, 3)):
            states = STATES if start == (0, 2) else [p for p in STATES if min(p) >= 2]
            for rest in product(states, repeat=length - 1):
                check((start,) + rest)
        print(length, dict(stats), flush=True)
