"""Compare two-socket transports, signed edge loads, and a quartet fiber."""

from functools import lru_cache
from itertools import combinations, product

from verify_tree_quartet_surface_tests import orders


def check_transport():
    # From the first tree to the second on socket i. The two other edge
    # coordinates are the oriented sums of sockets {0,1} and {0,2}.
    def row(word):
        return (*word, word[0] + word[1], word[0] + word[2])

    def pair(i, j):
        return row(tuple(int(k == i) - int(k == j) for k in range(4)))

    cost = [[sum(map(abs, pair(i, j))) for j in range(4)] for i in range(4)]
    lower_bounds = []
    for tail in product(range(-4, 5), repeat=3):
        potential = (0, *tail)
        if all(abs(potential[i] - potential[j]) <= cost[i][j]
               for i, j in combinations(range(4), 2)):
            lower_bounds.append(potential)

    @lru_cache(None)
    def transport(word):
        if not any(word):
            return 0, ()
        i = next(k for k, value in enumerate(word) if value > 0)
        candidates = []
        for j, value in enumerate(word):
            if value < 0:
                rest = list(word)
                rest[i] -= 1
                rest[j] += 1
                total, transfers = transport(tuple(rest))
                candidates.append((total + cost[i][j], ((i, j), *transfers)))
        return min(candidates)

    checked = 0
    positive = 0
    for prefix in product(range(-4, 5), repeat=3):
        word = (*prefix, -sum(prefix))
        current = row(word)
        if not all(1 <= abs(x) <= 4 for x in current):
            continue
        total, transfers = transport(word)
        assert total == max(sum(x * y for x, y in zip(word, potential))
                            for potential in lower_bounds)
        pieces = [pair(i, j) for i, j in transfers]
        cancellation = 0
        for required, coordinates in zip(current, zip(*pieces)):
            assert sum(coordinates) == required
            cancellation += min(sum(max(0, x) for x in coordinates),
                                sum(max(0, -x) for x in coordinates))
        assert 2 * cancellation == total - sum(map(abs, current))
        if word == (2, -1, -3, 2):
            assert cancellation == 1
        checked += 1
        positive += cancellation > 0
    assert 0 < positive < checked
    return checked, positive


def check_quartets():
    def chain(labels):
        a, b, c, d = labels
        return (a, (b, (c, d)))

    first = (chain(range(4)), chain(range(4, 8)))
    # Double each leaf of an incompatible rooted quartet.
    a, b, c, d = ((i, i + 4) for i in range(4))
    second = (((a, c), b), d)

    def splits(tree):
        if isinstance(tree, int):
            return [frozenset((tree,))]
        left, right = (splits(child) for child in tree)
        return left + right + [left[-1] | right[-1]]

    first_splits = splits(first)
    second_splits = splits(second)
    groups = (frozenset(range(4)), frozenset(range(4, 8)))
    for group in groups:
        assert group in first_splits
        projected = [{tuple(i for i in order if i in group) for order in orders(tree)}
                     for tree in (first, second)]
        assert projected[0].isdisjoint(projected[1])
        # A basis for every balanced F5 word on this quartet.
        first_label = min(group)
        for second_label in group - {first_label}:
            word = [int(k == first_label) - int(k == second_label) for k in range(8)]
            assert all(sum(word[i] for i in marked) == 0 for marked in groups)

    restrictions = set(first_splits + second_splits)
    feasible = 0
    for other in product(range(1, 5), repeat=7):
        word = (1, *other)
        if all(sum(word[i] for i in cut) % 5 for cut in restrictions):
            feasible += 1
    assert feasible
    return feasible


if __name__ == "__main__":
    checked, positive = check_transport()
    print(f"{checked} integral K4 flows checked; {positive} require cancelling two-socket flows.")
    print(f"Two disjoint incompatible quartets miss both marks; {check_quartets()} normalized full words.")
