"""Finite checks for the dense-core theorem. No search over hypergraphs."""


def maximum_joint_omission(t):
    """All possible (union, intersection) sizes of four t-sets covering 3t+1."""
    n = 3 * t + 1
    states = {(t, t)}
    for _ in range(3):
        new = set()
        for union, common in states:
            for outside in range(min(t, n - union) + 1):
                for inside in range(min(t - outside, common) + 1):
                    if t - outside - inside <= union - common:
                        new.add((union + outside, inside))
        states = new
    return max(common for union, common in states if union == n)


def check():
    for t in range(1, 13):
        b = maximum_joint_omission(t)
        assert b == (t - 1) // 3
        r = 5 * t + 1 + b
        n, k = 3 * t + 1, 2 * t + 1
        assert n - b + 4 * (r - k) == 3 * r - 2
        assert k + 5 * (r - k) >= 3 * r - 2

    cases = 0
    for t in range(1, 51):
        for r in range(5 * t + 1, 5 * t + (t - 1) // 3 + 1):
            max_s = (r - 5 * t + 2) // 3
            for n in range(t, 4 * t + 1):
                b = (4 * t - n) // 3
                # Test the weakest allowed k. Increasing it only helps.
                k = (r + 3 + n - b + 3) // 4
                if k > n - t:
                    continue
                cases += 1
                assert k >= t and 2 * k - n >= max_s
                assert n >= 3 * t - b
                assert n + 4 * (r - k) - b <= 3 * r - 3
                # Common padding j when the triple still fits the budget.
                q = n - 3 * t + 2 * b
                for j in range(t + 1):
                    common_core = min(q, t - j)
                    lost = min(b, t - common_core - j)
                    assert n + 4 * (r - k) - lost - 2 * j <= 3 * r - 3
                for u in range(b):
                    core = n - 3 * t + b + u
                    assert t + 1 - core >= b
    print(f"Exact covering states for 12 core sizes and {cases} (t,r,n) cases passed.")


if __name__ == "__main__":
    check()
