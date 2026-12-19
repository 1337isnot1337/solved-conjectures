"""Finite diagnostics for the comb-or-ladder argument. Standard library only."""

from itertools import combinations, product


def check_cuts(limit=12):
    # One vertex at a time. Its membership indices in B_i and A_j
    # are each unique. Allow open ends where a window does not fit.
    count = 0
    for radius in range(2, limit + 1):
        last = 4 * radius + 1
        boundary = 2 * radius
        for i, j in product([None, *range(last + 1)], repeat=2):
            if i is not None and j is not None and j < i + 2:
                continue
            if i is not None and i + radius <= last:
                if j is None or j > i + radius:
                    continue
            if j is not None and j >= radius:
                if i is None or i < j - radius:
                    continue

            def crossing(s):
                direct = i is not None and j is not None and i < s < j
                left = (i in range(s - radius + 1, s)
                        and j not in range(s - radius + 1, s + 1))
                right = (j in range(s + 1, s + radius)
                         and i not in range(s, s + radius))
                assert left == right == direct
                assert not direct or s not in (i, j)
                return direct

            before = crossing(boundary) or i == boundary
            after = crossing(boundary + 1) or j == boundary + 1
            assert before == after
            count += 1
    return count


def check_tracks(limit=10):
    # Enumerate all short-step patterns for the second list.
    # Reject those with a step that is a sum of two or more steps.
    count = 0
    cases = [0, 0, 0]
    for n in range(2, limit + 1):
        for mask in range(1 << (n - 1)):
            steps = {i for i in range(1, n) if mask >> (i - 1) & 1}
            reachable = {0}
            for j in range(1, n):
                if any(j - d in reachable for d in steps):
                    reachable.add(j)
            if any(j - d in reachable for j in steps for d in steps if j > d):
                continue

            # Adjacency between the two lists is exactly the rungs.
            # For a long step, its proper multiples are forbidden
            # by the path using that repeated step.
            stride = min(steps, default=1)
            rail = int(stride > 1)
            index = [i * stride for i in range(n)]
            assert max(index) <= n * n
            ladder = 1 in steps

            def adjacent(a, b):
                s, x = a
                t, y = b
                if s != t:
                    return x == y
                delta = abs(x - y)
                if not s:
                    return delta == 1
                if delta < n:
                    return delta in steps
                assert delta % stride == 0 and stride in steps and delta > stride
                return False

            chosen = [(s, i) for s in (0, 1) for i in range(n)]
            for (s, i), (t, j) in combinations(chosen, 2):
                actual = adjacent((s ^ rail, index[i]), (t ^ rail, index[j]))
                expected = i == j if s != t else (not s or ladder) and abs(i - j) == 1
                assert actual == expected
            cases[2 if rail else int(ladder)] += 1
            count += 1
    assert all(cases)
    return count, cases


if __name__ == "__main__":
    print("Detour incidence patterns", check_cuts())
    print("Step patterns and cases", check_tracks())
