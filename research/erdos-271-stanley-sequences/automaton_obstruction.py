"""Return a missing extension for a proposed tail automaton, if one is forced."""
from collections import Counter, deque
from functools import cache
from itertools import combinations, product


def missing_extension(rows, target):
    base = len(rows[0])
    indices = range(len(rows))

    @cache
    def step(lane, digit):
        i, j, carry, strict = lane
        result = set()
        for x, ni in enumerate(rows[i]):
            if ni < 0:
                continue
            for y, nj in enumerate(rows[j]):
                if nj < 0 or (not strict and x > y):
                    continue
                c = base * carry + 2 * y - x - digit
                if abs(c) <= 1:
                    result.add((ni, nj, c, strict or x < y))
        return result

    # Each pair is a live target state and a possible ordered witness state.
    allowed = {
        (t, (i, j, c, True))
        for t, i, j, c in product(indices, indices, indices, (-1, 1))
    }
    allowed.update(
        (t, (i, i, c, False)) for t, i, c in product(indices, indices, (-1, 1))
    )
    allowed.update((t, (t, t, 0, False)) for t in indices)
    while True:
        retained = {
            (t, lane) for t, lane in allowed
            if all((nt, nxt) in allowed
                   for d, nt in enumerate(rows[t]) if nt >= 0
                   for nxt in step(lane, d))
        }
        if retained == allowed:
            break
        allowed = retained

    initial = target, frozenset(lane for t, lane in allowed if t == target)
    queue = deque([(initial, ())])
    seen = {initial}
    while queue:
        (t, lanes), word = queue.popleft()
        if t < 0 and not any(c == 0 and strict for _, _, c, strict in lanes):
            return word
        for d in range(base):
            nt = rows[t][d] if t >= 0 else -1
            successors = frozenset(nxt for lane in lanes for nxt in step(lane, d))
            key = nt, successors
            if key not in seen:
                seen.add(key)
                queue.append((key, word + (d,)))
    return None


if __name__ == "__main__":
    choices = []
    for digits in combinations(range(4), 2):
        for destinations in product(range(2), repeat=2):
            row = [-1] * 4
            for d, dest in zip(digits, destinations):
                row[d] = dest
            choices.append(tuple(row))
    lengths = Counter()
    for rows in product(choices, repeat=2):
        for state in range(2):
            word = missing_extension(rows, state)
            assert word is not None
            lengths[len(word)] += 1
    print("576 two-state tables, 1152 starting states:", sorted(lengths.items()))
