"""Exact projection and shortest-path checks for resolution-closed binary stars.

Each pair of leaves has either no constraint or a single forbidden word.
Run python3 verify_ternary_star_projection.py; no third-party modules are used.
"""

from collections import Counter, deque
from itertools import combinations, product


def literal_tables(size):
    pairs = list(combinations(range(size), 2))
    full = list(product((0, 1), repeat=size))
    partial = list(product((None, 0, 1), repeat=size))
    # A bit denotes one full assignment; a different bit denotes a forbidden
    # word on a particular pair. Partial assignments determine both masks.
    allowed_completions = []
    violated = []
    for row in partial:
        allowed_completions.append(sum(1 << k for k, x in enumerate(full)
                                       if all(a is None or a == b for a, b in zip(row, x))))
        clauses = 0
        for j, (u, v) in enumerate(pairs):
            if row[u] is not None and row[v] is not None:
                clauses |= 1 << (4 * j + 2 * row[u] + row[v])
        violated.append(clauses)
    return pairs, full, partial, allowed_completions, violated


def resolution_rules(pairs):
    # Form every resolvent literally by cancelling the opposite pivot values.
    # A single predicate per unordered pair rules out distinct parents sharing
    # both variables, so a one-variable (unit) resolvent is impossible.
    words = [(dict(zip(pair, values)), 1 << (4 * j + 2 * values[0] + values[1]))
             for j, pair in enumerate(pairs) for values in product((0, 1), repeat=2)]
    by_literals = {tuple(row.items()): bit for row, bit in words}
    rules = []
    for (left, lb), (right, rb) in combinations(words, 2):
        common = left.keys() & right.keys()
        if len(common) != 1:
            continue
        pivot = next(iter(common))
        if left[pivot] != right[pivot]:
            rest = left | right
            del rest[pivot]
            rules.append((lb | rb, by_literals[tuple(sorted(rest.items()))]))
    return rules


def check_paths(full, solutions):
    # Breadth-first distances in the induced solution graph are independent of
    # the implication order used to construct paths in the proof.
    total = 0
    size = len(full[0])
    for start in range(len(full)):
        if not (solutions >> start & 1):
            continue
        distance = {start: 0}
        queue = deque([start])
        while queue:
            v = queue.popleft()
            for i in range(size):
                w = v ^ (1 << i)
                if solutions >> w & 1 and w not in distance:
                    distance[w] = distance[v] + 1
                    queue.append(w)
        assert len(distance) == solutions.bit_count()
        for w, length in distance.items():
            assert length == (start ^ w).bit_count()
            total += w > start
    return total


def main():
    pairs, full, partial, completions, violated = literal_tables(4)
    rules = resolution_rules(pairs)
    complete_rows = [blocked for row, blocked in zip(partial, violated) if None not in row]
    histogram = Counter()
    partial_checks = extendible = path_checks = 0
    for choices in product(range(5), repeat=len(pairs)):
        clauses = sum(1 << (4 * j + x - 1) for j, x in enumerate(choices) if x)
        if any(clauses & parents == parents and not clauses & child for parents, child in rules):
            continue
        solutions = sum(1 << i for i, blocked in enumerate(complete_rows) if not clauses & blocked)
        for blocked, matches in zip(violated, completions):
            locally_valid = not (clauses & blocked)
            assert locally_valid == bool(matches & solutions)
            partial_checks += 1
            extendible += locally_valid
        path_checks += check_paths(full, solutions)
        histogram[clauses.bit_count()] += 1

    assert histogram == {0: 1, 1: 24, 2: 144, 3: 384, 4: 624, 5: 576, 6: 400}
    assert (partial_checks, extendible, path_checks) == (174393, 118481, 44760)

    # Without physical realizability assumptions a closed section can need
    # quadratically many clauses: every positive pair is independently forbidden.
    n = 12
    pair_set = set(combinations(range(n), 2))
    assert sum(x.bit_count() <= 1 for x in range(1 << n)) == n + 1
    for i, j in pair_set:
        x = (1 << i) | (1 << j)
        assert {p for p in pair_set if all(x >> k & 1 for k in p)} == {(i, j)}
    print(f"Closed systems {sum(histogram.values())}/15625; by clause count {dict(sorted(histogram.items()))}")
    print(f"Partial assignments {partial_checks}; extendible {extendible}; "
          f"distinct solution pairs at Hamming distance {path_checks}")
    print(f"Pairwise positive exclusions on {n} leaves: {len(pair_set)} indispensable clauses")


if __name__ == "__main__":
    main()
