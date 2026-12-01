"""Necessary low-digit tests for a Stanley sequence with one eventual mask."""
from collections import deque
from functools import cache


def residue_candidates(base):
    def extend(digits, start):
        if len(digits) ** 2 > base:
            reflected = {(2 * y - x) % base for x in digits for y in digits}
            if len(reflected) == base:
                yield digits
        for d in range(start, base):
            # Any new nontrivial modular progression must use the new digit.
            if any(
                (2 * x - d) % base in digits
                or (2 * d - x) % base in digits
                or (2 * x - d) % base == d
                for x in digits
            ):
                continue
            yield from extend(digits + (d,), d + 1)

    yield from extend((), 0)


def excluded(base, digits):
    @cache
    def advance(carry, strict, target):
        result = set()
        for x in digits:
            for y in digits:
                if not strict and x > y:
                    continue
                c = base * carry + 2 * y - x - target
                if abs(c) <= 1:
                    result.add((c, strict or x < y))
        return result

    # A selected adjacent sibling gives an additional forbidden strict carry.
    neighbors = (None, -1, 1) if any(d + 1 in digits for d in digits) else (None,)
    for neighbor in neighbors:
        initial = frozenset(
            (c, strict) for c in (-1, 0, 1) for strict in (False, True)
            if not (strict and (c == 0 or c == neighbor))
        )
        start = initial, True
        queue = deque([start])
        seen = {start}
        while queue:
            states, selected = queue.popleft()
            if not selected and (0, True) not in states:
                return True
            for d in range(base):
                next_states = frozenset(t for c, s in states for t in advance(c, s, d))
                key = next_states, selected and d in digits
                if key not in seen:
                    seen.add(key)
                    queue.append(key)
    return False


if __name__ == "__main__":
    for base in range(2, 26):
        masks = [d for d in residue_candidates(base) if not excluded(base, d)]
        print(base, len(masks), sorted({len(d) for d in masks}), masks if base == 10 else "")
