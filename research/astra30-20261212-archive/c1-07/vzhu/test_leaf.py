#!/usr/bin/env python3
"""Small, optional checks for the written coloring game proof."""
from functools import cache


def leaf(protected):
    """Exact minimax after Bob colors the satellite at X with v.

    Colors are bits. All extra satellite colors act identically to f.
    A zero mask indicates a played vertex. A newly emptied mask is tested
    on the move that produces it and is never passed down the recursion.
    """
    v, f = 4, 8
    base = 1 if protected == 1 else 3
    start = (base,) * 3 + (base | v,) * 7 + (v | f,) * 3
    adj = [set() for _ in start]

    def join(i, j):
        adj[i].add(j)
        adj[j].add(i)

    for x in range(3):
        for y in range(3, 10):
            join(x, y)
    for i in range(3):
        for y in (3 + 2 * i, 4 + 2 * i):
            join(10 + i, y)

    @cache
    def bob_wins(state, bob):
        if not any(state):
            return False
        for i, mask in enumerate(state):
            for color in (v, 1, 2, f):
                if not mask & color:
                    continue
                child = list(state)
                child[i] = 0
                for j in adj[i]:
                    if child[j] == color:
                        result = True
                        break
                    child[j] &= ~color
                else:
                    result = bob_wins(tuple(child), not bob)
                if result == bob:
                    return result
        return not bob

    assert bob_wins(start, False)
    print("protected", protected, "leaf states", bob_wins.cache_info().currsize)


if __name__ == "__main__":
    for p in (1, 2):
        leaf(p)
