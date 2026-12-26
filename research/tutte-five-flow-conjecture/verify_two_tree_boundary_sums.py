"""Finite-field certificates for sums of nowhere-zero boundary words of two trees."""

from collections import defaultdict
from itertools import product


FIELD = frozenset(range(5))
UNITS = FIELD - {0}


def direct_coefficient(size, left, right):
    """Multiply in F5[x_1,...,x_size]/(x_i^3) and read the top coefficient."""
    terms = {(0,) * size: 1}
    for indices in (list(left) + list(right) + [tuple(range(size))] * 4):
        updated = defaultdict(int)
        for powers, coefficient in terms.items():
            for i in indices:
                if powers[i] < 2:
                    new = powers[:i] + (powers[i] + 1,) + powers[i + 1:]
                    updated[new] += coefficient
        terms = {term: value % 5 for term, value in updated.items() if value % 5}
    return terms.get((2,) * size, 0)


def tree_words(size, clusters):
    """List the first size leaf currents with their balanced root."""
    answers = []
    for word in product(UNITS, repeat=size):
        root = -sum(word) % 5
        if root and all(sum(word[i] for i in edge) % 5 for edge in clusters):
            answers.append((word, root))
    assert len(answers) == 4 * 3 ** (size - 1)
    return answers


def check_direct_sums(size, left, right):
    attained = set()
    for a, ar in tree_words(size, left):
        for b, br in tree_words(size, right):
            w = tuple((u + v) % 5 for u, v in zip(a, b))
            attained.add((w, ar))
    wanted = {(w, ar) for w in product(FIELD, repeat=size)
              for ar in UNITS if (-sum(w) - ar) % 5}
    assert attained == wanted
    return len(wanted)


def comb_pair(length):
    # x has index zero, the remaining successive labels have indices 1 through length.
    first = [tuple(range(i + 1)) for i in range(1, length)]
    second = [tuple(range(1, i + 1)) for i in range(2, length + 1)]
    return first, second


def check_coefficients():
    for length in range(2, 10):
        assert direct_coefficient(length + 1, *comb_pair(length)) == (3 - 3 ** (length - 2)) % 5
    # Contract one common four-leaf cluster. Its rooted pair coefficient is zero
    # for the first choice and nonzero for the second.
    shared = (0, 1, 2, 3)
    outer_left = [(0, 1)]
    outer_right = [(1, 2)]
    outer = direct_coefficient(3, outer_left, outer_right)
    assert outer == 2
    for inner_left, inner_right in (comb_pair(3), ([(0, 1), (2, 3)], [(0, 2), (1, 3)])):
        left = inner_left + [shared, shared + (4,)]
        right = inner_right + [shared, (4, 5)]
        inner = direct_coefficient(4, inner_left, inner_right)
        assert direct_coefficient(6, left, right) == inner * outer % 5
    print("Direct coefficients through eleven sockets and common-split products passed")


def advance(state, increment, moved_values):
    """Move one ordinary branch along the caterpillar path."""
    old_total, possible = state
    total = (old_total + increment) % 5
    rows = []
    for moved, row in zip(moved_values, possible):
        next_row = {(v + step) % 5 for v in row for step in FIELD - {0, increment}}
        rows.append(frozenset(next_row - {total, -moved % 5}))
    return total, tuple(rows)


def supported(state, moved_target, moved_values):
    total, possible = state
    valid = UNITS - {(total + moved_target) % 5}
    reached = {(moved + end) % 5 for moved, row in zip(moved_values, possible) for end in row}
    return valid, valid & reached


def check_long_move():
    # Overall scaling reduces the moved target to 0 or 1.
    expected_sizes = {0: (5, 21, 29, 37, 37, 37, 37, 37),
                      1: (5, 19, 24, 29, 29, 29, 29, 29)}
    for moved_target in (0, 1):
        moved_values = sorted(UNITS - {moved_target})
        initial = (0, tuple(frozenset({0}) for _ in moved_values))
        frontier = {initial}
        fourth = set()
        for length, expected in enumerate(expected_sizes[moved_target], 1):
            frontier = {advance(state, inc, moved_values) for state in frontier for inc in FIELD}
            assert len(frontier) == expected
            failures = 0
            for state in frontier:
                valid, reached = supported(state, moved_target, moved_values)
                assert reached
                failures += len(valid - reached)
            assert failures == (2 if moved_target == 1 and length == 3 else 0)
            if length == 4:
                fourth = frontier
        assert frontier == fourth
        if moved_target == 1:
            witness = initial
            for inc in (3, 2, 4):
                witness = advance(witness, inc, moved_values)
            valid, reached = supported(witness, moved_target, moved_values)
            assert 1 in valid - reached
    print("All prefix states returned at step eight to the complete step-four frontier")
    print("Only the three-branch move can miss a specified root split")


if __name__ == "__main__":
    check_coefficients()
    checks = sum(check_direct_sums(3, [(0, 1)], [pair])
                 for pair in ((0, 1), (0, 2), (1, 2)))
    checks += check_direct_sums(5, *comb_pair(4))
    print(f"Direct tree-boundary addition passed for {checks} prescribed roots and targets")
    check_long_move()
