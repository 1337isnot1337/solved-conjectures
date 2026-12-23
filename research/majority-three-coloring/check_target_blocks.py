"""Exact checks for TARGET-BLOCKS.md. Run with Python 3, assertions enabled."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb


def common(size, cap):
    return sum(comb(size, i) * comb(size - i, j)
               for i in range(min(size, cap) + 1)
               for j in range(min(size - i, cap) + 1)
               if size - i - j <= cap)


def by_prefix(size, cap):
    # Append one color at a time, discarding a prefix as soon as it exceeds a cap.
    counts = {(0, 0, 0): 1}
    for _ in range(size):
        nxt = Counter()
        for state, ways in counts.items():
            for i, used in enumerate(state):
                if used < cap:
                    nxt[state[:i] + (used + 1,) + state[i+1:]] += ways
        counts = nxt
    return sum(counts.values())


def check_counts():
    for hits, cap, base, expected in (
        (62, 25, 288982, 4401888603430460844945732750280656),
        (63, 26, 293592, 13976434856900991063417238401537168),
        (64, 27, 296083, 25899447785720303810944965153924240),
    ):
        assert cap + 73 - hits == 36
        assert common(73, cap) == by_prefix(73, cap) == expected
        assert base**73 <= expected * 100000**73 < (base+1)**73
        print(f"{hits} hits, cap {cap}, {expected} choices, base >= {base}/100000")


def check_lists():
    # Order of the lists does not affect the count. Keep all vertices labeled
    # when enumerating choices. Check each single compression as well as F.
    colors = range(5)
    lists = list(combinations(colors, 3))
    comparisons = 0
    for size in range(1, 6):
        counts = {}
        for family in combinations_with_replacement(lists, size):
            maxima = Counter(max(Counter(row).values()) for row in product(*family))
            counts[family] = [sum(maxima[m] for m in range(1, cap+1))
                              for cap in range(size+1)]
        for family, before in counts.items():
            for a, z in combinations(colors, 2):
                shifted = tuple(sorted(
                    tuple(sorted(a if x == z and a not in row else x for x in row))
                    for row in family))
                if shifted == family:
                    continue
                for cap, after in enumerate(counts[shifted]):
                    assert before[cap] >= after >= common(size, cap)
                    comparisons += 1
    print(f"{comparisons} list compression comparisons")


def check_family(length=85):
    blocks = [set(range(i*73, i*73+73)) for i in range(length)]
    extra = set(range(length*73, length*73+9))
    out = {v: blocks[0] for v in extra}
    for i, block in enumerate(blocks):
        start = 73 * ((i+1) % length)
        for v in block:
            out[v] = extra | {start + (v+j) % 73 for j in range(64)}
    incoming = Counter(w for row in out.values() for w in row)
    for v, row in out.items():
        target = blocks[0 if v in extra else (v//73 + 1) % length]
        assert v not in row and len(row) == 73 and len(row & target) >= 64
    assert all(incoming[w] == 73*length for w in extra)
    assert (73-6-len(extra))*length > 4874
    print(f"order {len(out)}, maximum indegree {max(incoming.values())}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled.")
    check_counts()
    check_lists()
    check_family()
