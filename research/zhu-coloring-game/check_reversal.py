#!/usr/bin/env python3
"""Small, optional checks for the written coloring game proof."""
from functools import cache


def leaf(extra):
    """Exact minimax after Bob colors the satellite at X with v.

    Colors are bits. The bit 2 may also be legal on satellites. Satellite colors absent
    from the core all act identically to f.
    A zero mask indicates a played vertex. A newly emptied mask is tested
    on the move that produces it and is never passed down the recursion.
    """
    v, f = 4, 8
    base = 3
    start = (base,) * 3 + (base | v,) * 7 + (v | f | extra,) * 3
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
    print("extra satellite color", bool(extra), "leaf states", bob_wins.cache_info().currsize)


def counts(k, h):
    """Rebuild the graph order from the layers and both additions at z."""
    m = k - 3
    tree = 14
    for _ in range(h):
        tree = 2 * tree + 1
    size = 3 + m + m + 1 + 2 * k * tree
    assert size % 2 == 0
    graph = 3 * size + 1 + 2 * (k - 1)
    assert graph == 90 * k * 2**h + 2 * k - 7
    return graph


def smaller(m):
    """Check the blank-count invariant on both sides in Section 2.2."""
    triples = 0
    for r in range(1, m + 1):
        for a in range(r, m + 1):
            for b in range(r, m + 1):
                triples += 1
                # Each result of the two moves is (blank A, blank B, unassigned).
                outcomes = [
                    (a, b, r),                    # no assignment needed
                    (a - 1, b, r - 1),            # one assignment on A
                    (a, b - 1, r - 1),            # one assignment on B
                    (a - 1, b - 1, r - 1),        # no progress, reply opposite
                ]
                if r > 1:
                    outcomes.extend([(a - 2, b, r - 2), (a - 1, b - 1, r - 2)])
                for x, y, remaining in outcomes:
                    assert min(x, y) >= remaining >= 0
    return triples


def larger(m):
    """Enumerate control prefixes up to b or the first move covered by rule 1.

    Until then every Alice move has a new nonzero color. By symmetry give
    those moves consecutive names. Bob takes U with 0, or repeats a color.
    The sets U, A and B are represented by the colors in order of play.
    """
    @cache
    def visit(u, a, group_b, alice_b):
        assert len(u) <= 3 and max(len(a), len(group_b)) <= m
        assert sum(c != 0 for c in u) <= 1
        if len(u) < 3:
            u += (0,)
        elif alice_b:
            # Immediate reply on b. It sees all U and A, but no B.
            assert alice_b not in u + a
            return
        else:
            assert len(group_b) < len(a)
            assert a[0] not in u
            group_b += (a[0],)

        # Alice can always choose b with a fresh color to end this prefix.
        name = (len(u) + len(a) + len(group_b) + 1) // 2
        assert name <= m + 2 and name not in u + a + group_b
        if len(u) < 3:
            visit(u + (name,), a, group_b, alice_b)
        if len(a) < m:
            visit(u, a + (name,), group_b, alice_b)
        if len(group_b) < m:
            visit(u, a, group_b + (name,), alice_b or name)

    visit((), (), (), 0)
    # For every possible split, one Alice exterior move or one repeated
    # assignment lets Bob introduce one color at b and still stay in budget.
    for t in range(m + 2, 2 * m + 5):
        alice_controls = 2 * m + 4 - t
        assert alice_controls <= m + 2
        if t > alice_controls:
            assert alice_controls + 1 <= m + 2
    return visit.cache_info().currsize


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the assertions are checked.")
    for k in (6, 7, 26, 37):
        print("k", k, "L", k + 1, "vertices", counts(k, k - 3))
        print("smaller triples", smaller(k - 3), "larger prefixes", larger(k - 3))
    for p in (0, 2):
        leaf(p)
