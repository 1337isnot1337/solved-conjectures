"""Verify the rank-two obstruction to every two-recipient repair.

Use python3 check_no_pair.py. Values are integers, with the common
denominator cleared. No external packages or floating-point comparisons.
"""

from itertools import combinations, product


AGENTS = range(4)
GOODS = range(11)
G = 10
ENDPOINTS = (
    (836, 702), (210, 110),
    (756, 926), (123, 33), (123, 33),
    (33, 123), (33, 123), (926, 756),
    (110, 210), (702, 836),
    (200, 200),
)
ROWS = tuple(
    tuple((5 - t) * a + t * b for a, b in ENDPOINTS)
    for t in (0, 1, 4, 5)
)
X = ((0, 1), (2, 3, 4), (5, 6, 7), (8, 9))


def value(i, bundle):
    return sum(ROWS[i][h] for h in bundle)


OLD = tuple(value(i, X[i]) for i in AGENTS)


def champions(bundle):
    return tuple(i for i in AGENTS if value(i, bundle) > OLD[i])


def minimal_envied(pool):
    for size in range(1, len(pool) + 1):
        for subset in combinations(pool, size):
            bundle = frozenset(subset)
            if champions(bundle) and all(not champions(bundle - {h}) for h in bundle):
                yield bundle, champions(bundle)


def efx(allocation):
    for i, j in product(AGENTS, repeat=2):
        for h in allocation[j]:
            if value(i, allocation[i]) < value(i, set(allocation[j]) - {h}):
                return False
    return True


def verify():
    assert sorted(h for b in X for h in b) == list(GOODS)[:-1]
    assert OLD == (5230, 5000, 5000, 5230)
    assert all(not champions(b) for b in X)
    assert not champions((G,))
    expected = ((0, (1,)), (2, (2, 3)), (7, (0, 1)), (9, (2,)))
    for i, (core, winners) in enumerate(expected):
        possible = list(minimal_envied(X[i] + (G,)))
        assert possible == [(frozenset((core, G)), winners)]
        assert i not in winners

    # Check the literal pair test and the stronger reallocation test.
    total = 0
    for i, j in combinations(AGENTS, 2):
        pool = X[i] + X[j] + (G,)
        choices = list(minimal_envied(pool))
        left = [e for e, c in choices if i in c]
        right = [e for e, c in choices if j in c]
        assert not any(e.isdisjoint(f) for e in left for f in right)
        total += 3 ** len(pool)
        for recipient in product((i, j, None), repeat=len(pool)):
            candidate = list(X)
            for k in (i, j):
                candidate[k] = tuple(h for h, u in zip(pool, recipient) if u == k)
            gains = [value(k, candidate[k]) - OLD[k] for k in (i, j)]
            if min(gains) >= 0 and max(gains) > 0:
                assert not efx(candidate), (i, j, candidate)
        print(i, j, len(choices), len(left), len(right), 3 ** len(pool))
    assert total == 5346

    # A simultaneous three-agent exchange works.
    partial = ((7, 3), (0, G), (2, 1), X[3])
    used = [h for b in partial for h in b]
    assert len(used) == len(set(used))
    assert efx(partial)
    assert all(value(i, partial[i]) > OLD[i] for i in range(3))
    print("All six pairs fail. A three-agent improvement exists.")

    complete = ((0, 1, 3), (7, 4, 5), (2, 8), (9, 6, G))
    assert sorted(h for b in complete for h in b) == list(GOODS)
    gains = tuple(value(i, complete[i]) - OLD[i] for i in AGENTS)
    assert gains == (615, 240, 410, 565)
    assert efx(complete)
    print("Complete EFX gains:", gains)


if __name__ == "__main__":
    verify()
