"""Small independent tests of three local arguments. Standard library only."""

from itertools import combinations, product


def separation():
    # All labelled triangle-free graphs through six vertices, in natural
    # and decreasing degree order, with several choices of the tolerance.
    tested = bad = 0
    for n in range(1, 7):
        pairs = list(combinations(range(n), 2))
        for bits in range(1 << len(pairs)):
            adj = [set() for _ in range(n)]
            for i, (u, v) in enumerate(pairs):
                if bits >> i & 1:
                    adj[u].add(v)
                    adj[v].add(u)
            if any(adj[u] & adj[v] for u, v in pairs if v in adj[u]):
                continue
            for a in range(4):
                for vertices in (range(n), sorted(range(n), key=lambda x: -len(adj[x]))):
                    rep = {}
                    groups = {}
                    for x in vertices:
                        s = next((s for s in groups if len(adj[x] ^ adj[s]) <= a), x)
                        rep[x] = s
                        groups.setdefault(s, set()).add(x)
                    degrees = [0] * n
                    misses = {s: set() for s in groups}
                    charged = [0] * n
                    for u, v in pairs:
                        if v not in adj[u]:
                            continue
                        s, t = rep[u], rep[v]
                        if v not in adj[s]:
                            charged[u] += 1
                        elif u not in adj[t]:
                            charged[v] += 1
                        elif t not in adj[s]:
                            assert s != t
                            bad += 1
                            if max(len(groups[s]), len(groups[t])) <= 2 * a:
                                degrees[u] += 1
                                degrees[v] += 1
                            if min(len(groups[s]), len(groups[t])) > 2 * a:
                                misses[s].add(t)
                                misses[t].add(s)
                    assert max(charged) <= a and max(degrees) <= 2 * a * a
                    for s, others in misses.items():
                        count, size = len(others), len(groups[s])
                        assert count <= 4 * a
                        assert count * size <= 2 * a * size + a * count
                    tested += 1
    assert bad
    return tested, bad


def windows():
    # Test one point's contribution to the two distances, including
    # detours longer than L and points with just one incidence.
    tested = mismatch = dropped = gained = 0
    for length in range(2, 26):
        s = length
        for i, j in product([None, *range(2 * length + 2)], repeat=2):
            if i is not None and j is not None and j < i + 2:
                continue

            def past(t):
                return i in range(t - length + 1, t) and j not in range(t - length + 1, t + 1)

            future = j in range(s + 1, s + length) and i not in range(s, s + length)
            if past(s) != future:
                mismatch += 1
                if past(s):
                    assert j is None or j > i + length
                else:
                    assert i is None or i < j - length
            left, right = past(s) or i == s, past(s + 1) or j == s + 1
            if left and not right:
                dropped += 1
                assert i == s - length + 1 and (j is None or j > s + 1)
            if right and not left:
                gained += 1
                assert j == s + 1 and (i is None or i < s + 1 - length)
            tested += 1
    assert mismatch and dropped and gained
    return tested, mismatch, dropped, gained


def refinement():
    # All links between adjacent pairs of two-element sets on five
    # positions. Compare the longest missing-edge path with a direct
    # search for an independent choice on each interval.
    pairs = list(product(range(2), repeat=2))
    count = [0] * 5
    for masks in product(range(16), repeat=4):
        ranks = [[1, 1]]
        for mask in masks:
            ranks.append([1 + max((ranks[-1][a] for a in range(2)
                                   if not mask >> (2 * a + b) & 1), default=0)
                          for b in range(2)])
        for i, mask in enumerate(masks):
            for a, b in pairs:
                if ranks[i][a] == ranks[i + 1][b]:
                    assert mask >> (2 * a + b) & 1
        longest = max(map(max, ranks))
        direct = next(size for size in range(5, 0, -1)
                      if any(all(not masks[i + j] >> (2 * x[j] + x[j + 1]) & 1
                                 for j in range(size - 1))
                             for i in range(6 - size) for x in product(range(2), repeat=size)))
        assert longest == direct
        count[longest - 1] += 1
    assert min(count) > 0
    return count


if __name__ == "__main__":
    print("Partitions and exceptional uncharged edges", separation())
    print("Incidences, mismatches, losses and gains", windows())
    print("Link patterns by length", refinement())
