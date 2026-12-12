"""Local checks for COMPATIBLE-FACTOR-TURNS.md. Standard library only."""

from functools import cache


def compatible(j):
    return 2 * (1 << (j - 1).bit_length()) <= 3 * j


def turn(m):
    s = 1 << (m.bit_length() - 1)
    if m in (5, 10):
        return 2 * s, m // 5
    q = s // 3
    if (q - m) % 2:
        q += 1
    return s, (m - q) // 2


def path_counts(m, chords, start):
    """All simple paths in the ring plus chords, counted by vertices."""
    neighbors = [[(u + 1) % m, (u - 1) % m] for u in range(m)]
    for u, v in chords:
        neighbors[u].append(v)
        neighbors[v].append(u)
    counts = [set() for _ in range(m)]

    def visit(u, used):
        counts[u].add(len(used))
        for v in neighbors[u]:
            if v not in used:
                visit(v, used | {v})

    visit(start, {start})
    return counts


def strong(counts):
    a = min(counts)
    return 2 * max(counts) >= 3 * a and all(
        any(compatible(i + k) for i in counts) for k in range(1, 65 - a)
    )


def check_chords(m):
    _, d = turn(m)
    candidates = [
        (u, v) for u in range(m) for v in range(u + 2, m)
        if v - u != m - 1
        and not compatible(v - u + 1)
        and not compatible(m - v + u + 1)
    ]

    @cache
    def check(chords):
        blocked = {x for edge in chords for x in edge}
        values = path_counts(m, chords, 0)
        for v in range(1, m):
            if v not in blocked and strong(values[v]):
                exits = {v}
                break
        else:
            exits = {d, m - d}
            assert exits.isdisjoint(blocked), (m, chords, values)

        for u, v in candidates:
            if u not in exits and v not in exits:
                continue
            # Closing any pre-existing u-v path with uv preserves its count.
            if any(map(compatible, path_counts(m, chords, u)[v])):
                continue
            check(chords | {(u, v)})

    check(frozenset())
    return check.cache_info().currsize


def check_turn(m):
    s, d = turn(m)
    a, b, q = d + 1, m - d + 1, m - 2 * d
    assert 1 <= d and 2 * d < m
    assert s - 2 <= 3 * q <= s + 2 and 2 * a <= s + 2
    assert a <= 2 * q and 3 * b > 2 * s - 6
    assert all(
        compatible(j) or compatible(j + q) for j in range(a + 1, 2 * s + 1)
    )
    assert compatible(q + 2) or compatible(2 * a)


if __name__ == "__main__":
    for m in range(3, 1025):
        if not compatible(m):
            check_turn(m)
    states = {m: check_chords(m) for m in range(3, 65) if not compatible(m)}
    print("Chord states per length:", states)
    print("Total states:", sum(states.values()))
