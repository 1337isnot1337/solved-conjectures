"""Check the two finite prefixes for the Rosen partner-window bound.

Run with Python 3.8 or newer. Only integer arithmetic is used. The split
at sqrt(H) in the proof uses H = 16,000,000. No input data are needed.
"""

from array import array
from math import isqrt


H = 16_000_000
SCALE = 1_000_000


def check():
    # future[n] counts positive unordered pairs, including the diagonal.
    future = array("H", [0]) * (H + 1)
    terms = []
    count = 0
    sum_upper = 0
    least_slack = None
    tight_at = None
    max_num, max_den = 0, 1

    def check_weight(n):
        # SCALE times (J(n) + sqrt(n)) is at least lhs.
        nonlocal least_slack, tight_at
        lower = isqrt(SCALE * SCALE * n)
        lhs = (len(terms) + 1) * lower - sum_upper
        slack = 13 * lhs - 10 * SCALE * n
        if slack < 0:
            raise ArithmeticError(("weighted inequality", n, slack))
        if least_slack is None or slack < least_slack:
            least_slack, tight_at = slack, n
        return lower

    for n in range(1, H + 1):
        count += future[n]
        if count < n:
            if count != n - 1:
                raise ArithmeticError(("deficit", n, count))
            count += 1  # the pair (0,n)
            sum_upper += check_weight(n) + 1
            terms.append(n)
            for a in terms:
                if a + n > H:
                    break
                future[a + n] += 1
        if 4 * count > 5 * n:
            raise ArithmeticError(("pair count", n, count))
        if count * max_den > max_num * n:
            max_num, max_den = count, n

    check_weight(H)
    print("cutoff", H, "positive terms", len(terms), "last", terms[-1])
    print("initial terms", *terms[:11])
    print("pair count at cutoff", count)
    print("largest ratio", max_num, "/", max_den)
    print("minimum scaled slack", least_slack, "at", tight_at)


if __name__ == "__main__":
    check()
