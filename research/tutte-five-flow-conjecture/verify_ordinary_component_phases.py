"""Compare the fixed-bank phase formula with direct five-flow enumeration."""

from functools import lru_cache
from itertools import combinations

from verify_singly_marked_cut import crossing_count, physical


def phase_counts(n, edges, bank):
    """Return the flow count, Laplacian rows, and reference right-hand side."""
    ordinary = [[] for _ in range(n)]
    crossing = []
    for v, w in edges:
        if (bank >> v ^ bank >> w) & 1:
            crossing.append((w, v) if bank >> v & 1 else (v, w))
        else:
            ordinary[v].append(w)
            ordinary[w].append(v)

    color = [-1] * n
    component = [-1] * n
    parts = []
    for start in range(n):
        if color[start] >= 0:
            continue
        color[start] = 0
        component[start] = len(parts)
        part = [start]
        for v in part:
            for w in ordinary[v]:
                if color[w] == color[v]:
                    return 0, (), None
                if color[w] < 0:
                    color[w] = color[v] ^ 1
                    component[w] = component[start]
                    part.append(w)
        parts.append(part)

    rows = [0] * len(parts)
    rhs = sum((len(part) % 2) << i for i, part in enumerate(parts))
    for v, w in crossing:
        i, j = component[v], component[w]
        reversal = (1 << i) ^ (1 << j)
        rows[i] ^= reversal
        rows[j] ^= reversal
        ref_tail = v if color[v] != color[w] else w
        rhs ^= 1 << component[ref_tail]

    @lru_cache(maxsize=None)
    def root_matchings(vertices):
        if vertices == 0:
            return 1
        first = (vertices & -vertices).bit_length() - 1
        return sum(root_matchings(vertices ^ (1 << first) ^ (1 << w))
                   for w in ordinary[first] if vertices >> w & 1)

    count = 0
    for phase in range(0, 1 << len(parts), 2):
        product = sum(((row & phase).bit_count() % 2) << i
                      for i, row in enumerate(rows))
        if product != rhs:
            continue
        marks = 0
        high = [color[v] ^ (phase >> component[v] & 1) for v in range(n)]
        for v, w in crossing:
            tail = v if high[v] != high[w] else w
            if marks >> tail & 1:
                break
            marks |= 1 << tail
        else:
            count += 2 * root_matchings(((1 << n) - 1) ^ marks)
    return count, tuple(rows), rhs


def cycle(start, length):
    return [(start + i, start + (i + 1) % length) for i in range(length)]


if __name__ == "__main__":
    cube = [(i, i ^ bit) for i in range(8) for bit in (1, 2, 4) if i < i ^ bit]
    labels = list(combinations(range(5), 2))
    petersen = [(i, j) for i, a in enumerate(labels) for j, b in enumerate(labels[:i])
                if set(a).isdisjoint(b)]
    for n, edges in ((8, cube), (10, petersen)):
        direct = physical(n, edges)
        for bank in range(1 << n):
            count, _, _ = phase_counts(n, edges, bank)
            assert count == direct[bank]
        print(f"{1 << n} banks on {n} vertices agree with direct flow enumeration")

    rings = cycle(0, 8) + cycle(8, 4) + cycle(12, 4)
    original = [(v, 8 + v) for v in range(8)]
    switched = original.copy()
    switched[0], switched[5] = (0, 13), (5, 8)
    bank = ((1 << 8) - 1) << 8
    before, old_rows, old_rhs = phase_counts(16, rings + original, bank)
    after, new_rows, new_rhs = phase_counts(16, rings + switched, bank)
    assert before >= 12 and after == 0
    assert old_rows == new_rows == (0, 0, 0)
    assert old_rhs == 0 and new_rhs.bit_count() == 2
    print(f"Same three-cycle quotient, {before} and {after} flows on the prescribed bank")
    two_sources = (1 << 0) | (1 << 5)
    repaired, star, _ = phase_counts(16, rings + switched, two_sources)
    assert len(star) == 3 and len(set(star)) == 3
    assert star[0] ^ star[1] ^ star[2] == 0
    assert repaired == crossing_count(16, rings + switched, two_sources) == 12
    print(f"Moving the bank to the two sources gives {repaired} flows")
