"""Compare fixed bridge directions and protection quotas with exact orientations."""

from itertools import combinations, combinations_with_replacement, product


def indegrees(order, edges):
    candidates = set()
    for choices in product((0, 1), repeat=len(edges)):
        counts = [0] * order
        for edge, end in zip(edges, choices):
            counts[edge[end]] += 1
        candidates.add(tuple(counts))
    return candidates


def check_block(edges):
    order = max(max(edge) for edge in edges) + 1
    base_degree = [0] * order
    for u, v in edges:
        base_degree[u] += 1
        base_degree[v] += 1
    possible = indegrees(order, edges)
    tests = hits = 0
    for stub_count in range(4):
        for owners in combinations_with_replacement(range(order), stub_count):
            degree = [base_degree[v] + owners.count(v) for v in range(order)]
            if any(d not in (2, 3, 4) for d in degree):
                continue
            cubic = [v for v, d in enumerate(degree) if d == 3]
            for bits in product((0, 1), repeat=stub_count):
                added = [sum(bit for v, bit in zip(owners, bits) if v == site)
                         for site in range(order)]
                parity = [((1 if d == 3 else d // 2) - a) % 2
                          for d, a in zip(degree, added)]
                if (sum(parity) - len(edges)) % 2:
                    continue
                balanced = []
                for counts in possible:
                    if any(k % 2 != p for k, p in zip(counts, parity)):
                        continue
                    total = [k + a for k, a in zip(counts, added)]
                    if all(d == 3 or 2 * k == d for d, k in zip(degree, total)):
                        balanced.append({v for v in cubic if total[v] == 1})
                for count in range(min(len(cubic), 3 - stub_count) + 1):
                    for protection in combinations(cubic, count):
                        assert any(set(protection) <= good for good in balanced)
                        tests += 1
                        hits += count > 0 and stub_count > 0
    return tests, hits


if __name__ == "__main__":
    cycles = [[(v, (v + 1) % n) for v in range(n)] for n in range(2, 7)]
    blocks = cycles + [
        list(combinations(range(4), 2)),
        cycles[1] + [(0, 3), (3, 4), (4, 0)],
        cycles[3] + [(0, 2), (2, 4)],
        cycles[4] + [(0, 3), (1, 4), (2, 5)],
        [(0, 1), (0, 1), (1, 2), (1, 2)],
        [(0, 0), (0, 1), (0, 1)],
        [(0, 0)],
    ]
    counts = [check_block(edges) for edges in blocks]
    print(f"{sum(x for x, _ in counts)} parity-compatible block prescriptions, "
          f"including {sum(y for _, y in counts)} with both protection and bridges")

    # In a subdivided K4 with its bridge attached to the new site,
    # every old site is cubic in the unsplit graph. The leaf must send.
    leaf = [e for e in combinations(range(4), 2) if e != (0, 1)]
    leaf += [(0, 4), (4, 1)]
    counts = indegrees(5, leaf)
    sides = {incoming for incoming in (0, 1) if any(
        all((value + (incoming if v == 4 else 0)) % 2 == 1
            for v, value in enumerate(row)) for row in counts)}
    assert sides == {0}
    print("Four forced leaf directions overload the common degree-four site")
