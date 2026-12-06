"""Compute the finest partition in (SC2), and verify exact extension on small instances."""

from collections import Counter, deque
from itertools import product
from math import prod
from random import Random


def source_side(rewards, block_count, cost, scale):
    """Maximum closure by augmenting paths. Each reward names its required blocks."""
    source = block_count + len(rewards)
    sink = source + 1
    residual = [{} for _ in range(sink + 1)]
    infinity = 1 + scale * sum(rewards.values())

    def add_arc(u, v, capacity):
        residual[u][v] = capacity
        residual[v][u] = 0

    for block in range(block_count):
        add_arc(block, sink, cost)
    for node, (required, count) in enumerate(rewards.items(), start=block_count):
        add_arc(source, node, scale * count)
        for block in required:
            add_arc(node, block, infinity)

    while True:
        parent = {source: source}
        queue = deque([source])
        while queue and sink not in parent:
            u = queue.popleft()
            for v, capacity in residual[u].items():
                if capacity and v not in parent:
                    parent[v] = u
                    queue.append(v)
        if sink not in parent:
            return {block for block in range(block_count) if block in parent}
        v = sink
        path = []
        while v != source:
            u = parent[v]
            path.append((u, v))
            v = u
        delta = min(residual[u][v] for u, v in path)
        for u, v in path:
            residual[u][v] -= delta
            residual[v][u] += delta


def finest_partition(variable_count, scopes, alphabet_size):
    """Variables are 0,...,n-1. Repeating a scope counts separate forbidden orbits."""
    if alphabet_size not in (2, 4) or variable_count < 0:
        raise ValueError("requires a nonnegative variable count and alphabet size 2 or 4")
    scopes = [frozenset(scope) for scope in scopes]
    if any(len(scope) < 2 or min(scope) < 0 or max(scope) >= variable_count for scope in scopes):
        raise ValueError("each scope must use at least two distinct variables in range")
    scale = variable_count + 1
    cost = (alphabet_size // 2) * scale + 1
    blocks = []
    for v in range(variable_count):
        owner = {i: j for j, block in enumerate(blocks) for i in block}
        rewards = Counter()
        for scope in scopes:
            if max(scope) > v:
                continue
            required = frozenset(owner[i] for i in scope if i != v)
            if len(required) + int(v in scope) > 1:
                rewards[required] += 1
        chosen = source_side(rewards, len(blocks), cost, scale)
        merged = frozenset([v]).union(*(blocks[j] for j in chosen))
        blocks = [block for j, block in enumerate(blocks) if j not in chosen]
        blocks.append(merged)
    return tuple(sorted(blocks, key=min))


def all_partitions(items):
    if not items:
        yield ()
        return
    first, *rest = items
    for parts in all_partitions(rest):
        yield (frozenset([first]),) + parts
        for i, part in enumerate(parts):
            yield (part | {first},) + parts[:i] + parts[i + 1:]


def relative(values, alphabet_size):
    return tuple((v - values[0]) % alphabet_size for v in values)


def internal_solutions(block, restrictions, alphabet_size):
    block = sorted(block)
    positions = {v: i for i, v in enumerate(block)}
    tests = [(tuple(positions[v] for v in scope), word) for scope, word in restrictions
             if all(v in positions for v in scope)]
    for tail in product(range(alphabet_size), repeat=len(block) - 1):
        values = (0,) + tail
        if all(relative([values[i] for i in indices], alphabet_size) != word
               for indices, word in tests):
            yield values


def self_check():
    rng = Random(375362)
    unsatisfiable = 0
    nontrivial = 0
    for index in range(256):
        d = 2 if index % 2 else 4
        n = rng.randint(2, 6)
        restrictions = set()
        for _ in range(rng.randrange(3 * n + 1)):
            scope = tuple(sorted(rng.sample(range(n), rng.randint(2, n))))
            word = (0,) + tuple(rng.randrange(d) for _ in scope[1:])
            restrictions.add((scope, word))
        scopes = [frozenset(scope) for scope, _ in restrictions]
        actual = finest_partition(n, scopes, d)

        def score(parts):
            return (sum(sum(scope <= block for scope in scopes) for block in parts)
                    - (d // 2) * (n - len(parts)), len(parts))

        candidates = list(all_partitions(list(range(n))))
        best = max(map(score, candidates))
        assert [frozenset(parts) for parts in candidates if score(parts) == best] == [frozenset(actual)]
        expected = prod(sum(1 for _ in internal_solutions(block, restrictions, d)) for block in actual)
        lifted = set()
        for solution in internal_solutions(range(n), restrictions, d):
            lifted.add(tuple(relative([solution[i] for i in sorted(block)], d) for block in actual))
        assert len(lifted) == expected
        unsatisfiable += not lifted
        nontrivial += 1 < len(actual) < n
    assert unsatisfiable and nontrivial
    print(f"256 exact partition and extension checks, {unsatisfiable} infeasible and "
          f"{nontrivial} with a proper nonsingleton block")


if __name__ == "__main__":
    self_check()
