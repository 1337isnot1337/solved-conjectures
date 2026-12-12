"""Check paired visit parities, physical orientations and an exact Euler-word splice."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product


def edges(word):
    return list(zip(word, word[1:] + word[:1]))


def visit_profiles(word):
    n = len(word) // 2
    profiles = []
    for selected in range(1 << n):
        seen = odd_ranks = rank = 0
        for vertex in word:
            bit = 1 << vertex
            if seen & bit == selected & bit:
                if rank % 2:
                    odd_ranks |= bit
                rank += 1
            seen |= bit
        assert rank == n
        profiles.append(odd_ranks)
    return profiles


def syndrome(ranks, matching):
    return sum((((ranks >> v) ^ (ranks >> w)) & 1) << i
               for i, (v, w) in enumerate(matching))


def perfect_matchings(vertices):
    if not vertices:
        yield ()
        return
    first, *others = vertices
    for j, partner in enumerate(others):
        for tail in perfect_matchings(others[:j] + others[j + 1:]):
            yield ((first, partner),) + tail


def interlacement(word):
    visits = [[j for j, v in enumerate(word) if v == site]
              for site in range(len(word) // 2)]
    return [[a < c < b < d or c < a < d < b for c, d in visits]
            for a, b in visits]


def path_count(adj, matching, s, t):
    """Orient the path from s. Arrival at a new block fixes its departure site."""
    block = {v: i for i, pair in enumerate(matching) for v in pair}
    mate = {u: v for a, b in matching for u, v in ((a, b), (b, a))}

    @lru_cache(maxsize=None)
    def extend(last, remaining):
        if not remaining:
            return int(last == t)
        total = 0
        for site, joined in enumerate(adj[last]):
            bit = 1 << block[site]
            if joined and remaining & bit and (block[site] != block[t] or remaining == bit):
                total += extend(mate[site], remaining ^ bit)
        return total

    return extend(mate[s], ((1 << len(matching)) - 1) ^ (1 << block[s]))


def verify_pin_table(word, matching, pins, ranks):
    m = len(matching)
    tables = Counter()
    for selected, profile in enumerate(ranks):
        target = syndrome(profile, matching)
        for s, t in pins:
            tables[s, t, target, selected >> s & 1, selected >> t & 1] += 1
    adj = interlacement(word)
    checked = 0
    for s, t in pins:
        parity = path_count(adj, matching, s, t) % 2
        for target in range(1 << m):
            for a, b in product(range(2), repeat=2):
                count = tables[s, t, target, a, b]
                if target.bit_count() % 2 == m % 2:
                    assert count % 2 == parity
                    checked += 1
                else:
                    assert count == 0
    return tables, checked


def verify_odd_orientations(word, rank_profiles):
    """Enumerate ordinary edge orientations independently of chosen visits."""
    n = len(word) // 2
    ordinary = edges(word)
    actual = Counter()
    for flips in range(1 << len(ordinary)):
        degree = [0] * n
        for i, (u, v) in enumerate(ordinary):
            degree[v if flips >> i & 1 else u] += 1
        if all(d % 2 for d in degree):
            actual[sum(1 << v for v, d in enumerate(degree) if d == 3)] += 1
    expected = Counter(rank_profiles)
    expected.update(((1 << n) - 1) ^ mask for mask in rank_profiles)
    assert actual == expected
    return sum(actual.values())


def rotated(word, index):
    return word[index:] + word[:index]


def verify_splice(left, right, first_m, second_m):
    n = len(left) // 2
    matching = first_m + tuple((n + a, n + b) for a, b in second_m)
    cases = 0
    for li, ri in product((0, left.index(left[0], 1)), (0, right.index(right[0], 1))):
        w, v = rotated(left, li), rotated(right, ri)
        p, q = w[0], v[0]
        combined = w[:1] + [q + n] + w[1:] + [site + n for site in v[1:]]
        a = [syndrome(x, first_m) for x in visit_profiles(w)]
        b = [syndrome(x, second_m) for x in visit_profiles(v)]
        i = next(i for i, pair in enumerate(first_m) if p in pair)
        j = next(j for j, pair in enumerate(second_m) if q in pair)
        for x, profile in enumerate(visit_profiles(combined)):
            x1, x2 = x % (1 << n), x >> n
            toggled = ((x1 >> p | x2 >> q) & 1) == 0
            expected = (a[x1] ^ (toggled << i)) | ((b[x2] ^ (toggled << j)) << len(first_m))
            assert syndrome(profile, matching) == expected
            cases += 1
    return cases


def all_flows(order, arcs):
    """Assign cotree currents independently and enforce conservation from the leaves."""
    adj = [[] for _ in range(order)]
    for e, (u, v) in enumerate(arcs):
        adj[u].append((v, e, 1))
        adj[v].append((u, e, -1))
    reached = {0}
    queue = [0]
    tree = []
    for v in queue:
        for u, e, sign in adj[v]:
            if u not in reached:
                reached.add(u)
                queue.append(u)
                tree.append((u, v, e, -sign))
    assert len(reached) == order
    tree_edges = {e for _, _, e, _ in tree}
    free = [e for e in range(len(arcs)) if e not in tree_edges]
    for currents in product((1, 2), repeat=len(free)):
        value = [0] * len(arcs)
        divergence = [0] * order
        for e, x in zip(free, currents):
            u, v = arcs[e]
            value[e] = x
            divergence[u] += x
            divergence[v] -= x
        for v, parent, e, sign in reversed(tree):
            value[e] = (-sign * divergence[v]) % 3
            if value[e] == 0:
                break
            divergence[parent] += divergence[v]
        else:
            assert divergence[0] % 3 == 0
            yield tuple(value)


def mincut(order, arcs):
    return min(sum(((shore >> u) ^ (shore >> v)) & 1 for u, v in arcs)
               for shore in range(1, 1 << (order - 1)))


def verify_all_flow_splice(n, left, m, right):
    # Slot 0 leaves the gate, slot 1 arrives there. Parallel edges stay labeled.
    p, l = left[0]
    r, p_again = left[1]
    q, a = right[0]
    b, q_again = right[1]
    assert p == p_again and q == q_again
    arcs = [(p, q + n), (q + n, l), (r, a + n), (b + n, p)]
    arcs += left[2:] + [(u + n, v + n) for u, v in right[2:]]
    assert (mincut(n + m, arcs) >= 4) == (mincut(n, left) >= 4 and mincut(m, right) >= 4)
    cap_left = list(all_flows(n, left))
    cap_right = list(all_flows(m, right))
    sewn = set()
    for f, g in product(cap_left, cap_right):
        x, y = f[:2]
        z, w = g[:2]
        if y == z and (x + w - y) % 3:
            sewn.add(((x + w - y) % 3, x, y, w) + f[2:] + g[2:])
    assert sewn == set(all_flows(n + m, arcs))
    turns_l = sum(f[0] != f[1] for f in cap_left)
    turns_r = sum(f[0] != f[1] for f in cap_right)
    assert 2 * len(sewn) == len(cap_left) * len(cap_right) - turns_l * turns_r
    return len(sewn)


def verify_disconnected_complement():
    # Match across two quartic dipoles. A single word per component resets the rank.
    word = [0, 1, 0, 1]
    local = visit_profiles(word)
    matching = ((0, 2), (1, 3))
    joined = word + [v + 2 for v in word]
    profiles = [local[x & 3] | (local[x >> 2] << 2) for x in range(16)]
    cells, checked = verify_pin_table(joined, matching, [(0, 1)], profiles)
    assert all(value % 2 for value in cells.values())
    predicted = Counter()
    for flips in (0, 3, 12, 15):
        predicted.update(syndrome(row ^ flips, matching) for row in profiles)

    actual = Counter()
    for x, y in product(range(16), repeat=2):
        degree_x, degree_y = x.bit_count(), y.bit_count()
        if degree_x % 2 and degree_y % 2:
            degrees = [degree_x, 4 - degree_x, degree_y, 4 - degree_y]
            row = sum(1 << v for v, d in enumerate(degrees) if d == 3)
            actual[syndrome(row, matching)] += 1
    assert actual == predicted and actual[3] == 32
    return checked


def main():
    checked = physical = matching_count = 0
    small_words = ([0, 1, 2, 3, 0, 2, 1, 3],
                   [0, 3, 2, 1, 3, 0, 1, 2],
                   [0, 1, 2, 3, 4, 5, 0, 2, 4, 1, 5, 3])
    for word in small_words:
        ranks = visit_profiles(word)
        n = len(word) // 2
        physical += verify_odd_orientations(word, ranks)
        for matching in perfect_matchings(list(range(n))):
            pins = [(s, t) for s, t in combinations(range(n), 2)
                    if not any(s in pair and t in pair for pair in matching)]
            _, total = verify_pin_table(word, matching, pins, ranks)
            checked += total
            matching_count += 1

    checked += verify_disconnected_complement()
    splice_count = verify_splice(*small_words[:2], ((0, 1), (2, 3)), ((0, 3), (1, 2)))
    word = [0, 1, 2, 5, 6, 7, 4, 5, 8, 9, 12, 11, 8, 7, 10, 9,
            6, 3, 2, 15, 12, 13, 14, 11, 10, 13, 0, 3, 4, 1, 14, 15]
    matching = tuple((v, v + 8) for v in range(8))
    h_edges = {tuple(sorted(e)) for e in edges(word)}
    expected = {tuple(sorted((v, (v + d) % 16))) for v in range(16) for d in (1, 3)}
    assert h_edges == expected and len(h_edges) == 32
    g_edges = h_edges | set(matching)
    assert len(g_edges) == 40
    assert not any(all(edge in g_edges for edge in combinations(triple, 2))
                   for triple in combinations(range(16), 3))
    adj = interlacement(word)
    reached = {0}
    for _ in range(16):
        reached |= {v for u in reached for v in range(16) if adj[u][v]}
    assert len(reached) == 16
    assert path_count(adj, matching, 0, 2) == 37
    tables, count = verify_pin_table(word, matching, [(0, 2)], visit_profiles(word))
    counts = [tables[0, 2, 255, a, b] for a, b in product(range(2), repeat=2)]
    assert counts == [307, 309, 317, 315]
    caps = []
    for w in small_words[:2]:
        ordinary = edges(w)
        caps.append([ordinary[0], ordinary[-1]] + ordinary[1:-1] + [(0, 1), (2, 3)])
    cubic_dipole = [(0, 1), (1, 0), (0, 1)]
    splice_flows = [verify_all_flow_splice(4, caps[0], 4, caps[1]),
                    verify_all_flow_splice(2, cubic_dipole, 4, caps[1]),
                    verify_all_flow_splice(2, cubic_dipole, 2, cubic_dipole)]
    assert splice_flows[-1] == 0
    print(f"All unrestricted splice flows reproduced on three fixtures: {splice_flows}")
    print(f"{physical} physical odd orientations, {matching_count} small matchings, "
          f"{checked + count} admissible pinned target cells, {splice_count} labeled splices")
    print(f"16-site simple triangle-free example: 37 alternating paths, {counts} transversals, "
          f"{2 * sum(counts)} compatible base flows")


if __name__ == "__main__":
    main()
