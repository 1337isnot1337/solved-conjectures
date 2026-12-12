"""Optional finite checks for TREES.md, using Python 3.10+."""

from itertools import combinations


def progression(points):
    v = sorted(points)
    return all(v[j] - v[j - 1] == v[1] - v[0] for j in range(2, len(v)))


def scale_count(t):
    # Odds, then the multiples of four with even 2-adic valuation.
    return 0 if not t else (t + 1) // 2 + scale_count(t // 4)


def bound(left, right):
    n = left + right
    m = min(left, right)
    pairs = n * (n - 1) // 2
    triples = pairs - left // 2 - right // 2 - m
    first = left // 4 + right // 4 + 2 * (m // 2)
    second = scale_count(min(left // 6, right // 12))
    second += scale_count(min(right // 6, left // 12))
    return triples + first + second


def witness(left, right):
    ground = set(range(-left, right + 1))
    large = []
    for d in sorted(ground - {0}):
        patterns = [(1, 2, 4), (1, 2, -2)]
        if (d & -d).bit_length() % 2 and {-6 * d, 12 * d} <= ground:
            patterns.extend([(2, 4, 6, 12), (2, 4, 6, -6), (2, 3, 4, 6)])
        for pattern in patterns:
            row = frozenset([0] + [a * d for a in pattern])
            if row <= ground:
                large.append(row)
    assert len(set(large)) == len(large)
    assert all(not progression(x) for x in large)
    assert all(progression(x & y) for x, y in combinations(large, 2))
    # The possible triples are pairwise compatible. Only containment
    # in a larger row can obstruct one of them.
    pairs = {frozenset((0, a, b)) for a, b in combinations(ground - {0}, 2)}
    for x in large:
        for a, b in combinations(x - {0}, 2):
            pairs.discard(frozenset((0, a, b)))
    total = sum(len(x) - 2 for x in large) + sum(not progression(x) for x in pairs)
    assert total == bound(left, right)
    return len(large)


def prove_clique_bound(adjacent, weights, limit):
    """Check that no clique has weight above limit, with positive vertex weights."""

    def visit(vertices, budget):
        assert budget >= 0
        remaining = vertices
        scores = weights.copy()
        to_branch = []
        allowance = budget
        # An independent set contributes at most its common deducted
        # weight to any clique. All vertices paid off before the first
        # overrun together have maximum clique weight <= budget.
        while remaining:
            layer = []
            eligible = remaining
            while eligible:
                i = (eligible & -eligible).bit_length() - 1
                layer.append(i)
                eligible &= (eligible - 1) & ~adjacent[i]
            price = min(scores[i] for i in layer)
            allowance -= price
            for i in layer:
                scores[i] -= price
                if not scores[i]:
                    remaining ^= 1 << i
                    if allowance < 0:
                        to_branch.append(i)
        # Branch on the last unpaid vertex in the clique.
        for i in reversed(to_branch):
            visit(vertices & adjacent[i], budget - weights[i])
            vertices ^= 1 << i

    visit((1 << len(weights)) - 1, limit)


def exhaustive(left, right):
    # All crooked rows through zero, without any graph or layer reductions.
    points = sorted(set(range(-left, right + 1)) - {0})
    rows = []
    for k in range(2, len(points) + 1):
        for other in combinations(points, k):
            row = frozenset((0, *other))
            if not progression(row):
                rows.append(row)
    neighbours = [set() for _ in rows]
    for i, j in combinations(range(len(rows)), 2):
        if progression(rows[i] & rows[j]):
            neighbours[i].add(j)
            neighbours[j].add(i)
    order = sorted(range(len(rows)), key=lambda i: -len(neighbours[i]))
    label = {x: 1 << j for j, x in enumerate(order)}
    adjacent = [sum(label[j] for j in neighbours[i]) for i in order]
    weights = [len(rows[i]) - 2 for i in order]
    prove_clique_bound(adjacent, weights, bound(left, right))
    return len(rows)


def run():
    large = vertices = checks = full = 0
    for n in range(72):
        for left in range(n // 2 + 1):
            right = n - left
            large += witness(left, right)
            checks += 1
            if n <= 10:
                vertices += exhaustive(left, right)
                full += 1
    print(f"{checks} constructions with {large} large rows")
    print(f"{full} exact clique bounds with {vertices} candidate rows")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O so that assertions run")
    run()
