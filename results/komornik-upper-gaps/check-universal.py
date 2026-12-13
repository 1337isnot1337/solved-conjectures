"""Finite checks for the universal expansion proof. Run with Python 3."""

from fractions import Fraction


def check_two_branches(q, h, n):
    """Check the entire closed core, by sweeping exact word intervals."""
    R = 1 / (q - 1)
    assert q * q < q + 1 and 1 + q / (q + 1) < R - 2 * q * h
    sums = [Fraction(0)]
    for _ in range(n):
        sums = [q * p + digit for p in sums for digit in (0, 1)]
    assert len(set(sums)) == 2**n
    # Work in the coordinate q**n x. The count is constant between events.
    lo, hi = h * q**n, (R - h) * q**n
    events = [(lo, 0), (hi, 0)]
    for p in sums:
        events.extend(((p + q * h, 1), (p + R - q * h, -1)))
    count = 0
    least = len(sums)
    prev = None
    for endpoint, change in sorted(events):
        if prev is not None and lo <= prev < endpoint <= hi:
            least = min(least, count)
        count += change
        prev = endpoint
    # At a shared endpoint closed intervals only increase the count.
    assert least >= 2, (q, n, least)
    print(f"q={q} h={h} n={n} minimum={least}")


def check_splits():
    """Check the cut and the power gain on all subsets of a short grid."""
    tested = 0
    for mask in range(1, 1 << 10):
        A = {i for i in range(10) if mask & (1 << i)}
        # Every subset of {0,1,4,5} splits at the high, then low digit.
        for code in range(1, 16):
            B = {v for j, v in enumerate((0, 1, 4, 5)) if code & (1 << j)}
            steps = {b - c for b in B for c in B if b > c}
            heights = {}
            for a in sorted(A):
                heights[a] = 1 + max(
                    (heights[a - d] for d in steps if a - d in A), default=-1
                )
            M = 1 + max(heights.values())
            S = {a + b for a in A for b in B}
            assert len(S) ** M >= len(A) ** M * len(B)
            for i in range(M):
                left = {a + b for a in A if heights[a] <= i for b in B if b < 4}
                right = {a + b for a in A if heights[a] >= i for b in B if b >= 4}
                assert left.isdisjoint(right)
            tested += 1
    print(f"grid and shift pairs={tested}")


if __name__ == "__main__":
    check_two_branches(Fraction(3, 2), Fraction(1, 16), 9)
    check_two_branches(Fraction(8, 5), Fraction(1, 100), 13)
    check_splits()
