"""Cross-check the counts in ISOLATED.md. No graph is assumed as input."""

from itertools import combinations, product


def local():
    # Five changed neighbours. Count incidences of their set R
    # first at p, then at R, N and finally the remaining vertices.
    possible = set()
    for reached_fives in range(6):
        degree_sum = 30 - reached_fives
        for c, overlap in product((1, 3, 5), range(1, 21)):
            fixed_square = 70 - degree_sum + 2 * overlap
            common = 50 - (10 - c) - fixed_square
            if common < 0:
                continue
            first = degree_sum - 5 - (5 - c) - (10 - c)
            second = (12 * 5 + 50 - (5 - c) - fixed_square
                      - 25 - (5 - c) - (20 - 3 * c))
            for doubles in range(first // 2 + 1):
                singles = first - 2 * doubles
                if singles + 4 * doubles != second:
                    continue
                if c == 5 and not singles and common % 2:
                    continue
                possible.add((reached_fives, c, overlap))
    assert {u for u, _, _ in possible} == {0, 1}
    return sorted(possible)


def least_square(count, total):
    lo, rem = divmod(total, count)
    return rem * (lo + 1) ** 2 + (count - rem) * lo ** 2


def aggregate():
    cases = []
    survivors = []
    for s in range(1, 41):
        v = 40 - s
        for a in range(0, s + 1, 2):
            if 4 * a > 6 * (s - a) or a > 6 * v - 16 or 40 * a < 3 * s * v:
                continue
            target = 12 * s + 2 * s * s - (6 * s - a) - (36 * s - 11 * a)
            other = least_square(40, 6*s) + least_square(10, s) + least_square(4, s)
            cases.append((s, a, target, other + least_square(v, a)))
            if target < cases[-1][-1]:
                continue
            for Q in (8, 12, 16):
                if a > 6*v - 2*Q:
                    continue
                # At least Q-v sites have cap two. Relax all other caps.
                t = max(Q - v, 0)
                if any(sum(r) <= a and sum(i*i for i in r)
                       + least_square(v-t, a-sum(r)) <= target-other
                       for r in product(range(3), repeat=t)):
                    survivors.append((s, a, Q))
    assert len(cases) == 5 and survivors == [(34, 20, 8)]
    return cases


def cell():
    # Enumerate the two flips without choosing a centre.
    corners = list(product((0, 1), (2, 3)))
    pairs = list(combinations(range(4), 2))
    count = 0
    for edges in combinations(pairs, 2):
        if any(set(corners[i]).isdisjoint(corners[j]) for i, j in edges):
            continue
        if len({t for edge in edges for t in edge}) == 4:
            continue
        q = [4 - sum(i in corners[t] for edge in edges for t in edge)
             for i in range(4)]
        inactive = [(n + 1) // 2 for n in q]
        assert sum(inactive) == 6
        active = [10 - n for n in inactive]
        fives = [7 * active[i] + active[i ^ 1] + 6 * inactive[i] - 2 * q[i] - 68
                 for i in range(4)]
        assert sum(fives) == 20
        sixes = [active[i] - fives[i] for i in range(4)]
        forced = sum(max(0, 2 * (sixes[i] - fives[j]))
                     for i, j in product(range(2), range(2, 4)))
        assert 2 * forced > 6 * sum(sixes) - 4 * sum(fives)
        count += 1
    assert count == 4
    return count


if __name__ == "__main__":
    print("Local profiles (reached fives, c, overlap):", local())
    print("Degree cases:", aggregate())
    print("Excluded orientations:", cell())
