"""Exact finite certificate for dissociated subsets of powers of the plastic number."""

from collections import deque


ZERO = (0, 0, 0)
DIGITS = (-1, 0, 1)


def advance(state, digit):
    a, b, c = state
    return c + digit, a + c, b


def retreat(state, digit):
    a, b, c = state
    return b - a + digit, c, a - digit


def inside_box(state):
    a, b, c = state
    return max(map(abs, state)) <= 70 and abs(1600 * a + 2120 * b + 2809 * c) <= 6400


def reachable(move, allowed):
    seen = {ZERO}
    queue = deque([ZERO])
    while queue:
        current = queue.popleft()
        for digit in DIGITS:
            target = move(current, digit)
            if target not in seen and allowed(target):
                seen.add(target)
                queue.append(target)
    return seen


def up_to_sign(state):
    return max(state, tuple(-value for value in state))


def mask_graph(carries):
    empty = frozenset()
    states = [empty]
    index = {empty: 0}
    transitions = []
    for state in states:
        row = []
        for select in (0, 1):
            targets = {(1, 0, 0)} if select else set()
            for carry in state:
                for digit in DIGITS if select else (0,):
                    target = advance(carry, digit)
                    if target in carries:
                        targets.add(up_to_sign(target))
            if ZERO in targets:
                row.append(None)
                continue
            following = frozenset(targets)
            if following not in index:
                index[following] = len(states)
                states.append(following)
            row.append(index[following])
        transitions.append(row)
    return transitions


def certificate():
    forward = reachable(advance, inside_box)
    carries = reachable(retreat, forward.__contains__)
    assert len(forward) == 231 and len(carries) == 179
    assert (1, 0, 0) in carries
    assert all(tuple(-v for v in c) in carries for c in carries)
    transitions = mask_graph(carries)
    assert len(transitions) == 49

    values = [[0] * len(transitions)]
    for _ in range(9):
        prior = values[-1]
        values.append([
            max(digit + prior[target] for digit, target in enumerate(row) if target is not None)
            for row in transitions
        ])
    assert [v[0] for v in values] == [0, 1, 2, 3, 3, 3, 3, 4, 4, 4]
    assert all(high == low + 1 for low, high in zip(values[6], values[9]))
    print("231 forward carries, 179 returning carries, 49 safe states.")
    print("Every state satisfies V_9 = 1 + V_6. Initial maxima through width 9 verified.")


if __name__ == "__main__":
    certificate()
