"""Exact checks for Tengely, Ulas and Zygadło 3.3 and the last-index bounds. Standard library only."""

from collections import Counter


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def solutions(n, limit):
    """All nonempty solutions with start n, indices > n and last index <= limit."""
    # Keep every path even when several paths have the same residual.
    active = [(n, ())]
    for j in range(n + 1, limit + 1):
        following = []
        for q, used in active:
            for r, path in ((2 * q, used), (2 * q - j, used + (j,))):
                if r == 0:
                    if len(path) >= 2:
                        yield path
                elif 0 < r < j + 2:
                    following.append((r, path))
        active = following


def check_finite():
    counts = Counter()
    max_last = {}
    max_gapped = {}
    for n in range(1, 321):
        for a in solutions(n, 320):
            m, k = a[-1], len(a)
            require(sum(j << (m - j) for j in a) == n << (m - n), (n, a))
            if k > 7:
                continue
            counts[k] += 1
            max_last[k] = max(max_last.get(k, 0), m)
            if m != k + n:
                max_gapped[k] = max(max_gapped.get(k, 0), m)
            if m == (1 << (k + 1)) - 2:
                require(m == n + k, (n, a))
    require(counts == {2: 1, 3: 6, 4: 2, 5: 4, 6: 5, 7: 5}, counts)
    require(max_last == {k: (1 << (k + 1)) - 2 for k in counts}, max_last)
    require(max_gapped == {3: 8, 4: 14, 5: 22, 6: 32, 7: 32}, max_gapped)
    print("The solution counts and the two maxima agree with the small cases for 2 <= k <= 7.")


def check_one_omission():
    checked = 0
    for k in range(2, 321):
        predicted = {3} if k % 6 == 3 else set()
        h = 2
        while (j := (1 << h) - 2) <= k:
            if (k - h + 2) % (2 * j) == 0:
                predicted.add(j)
            h += 1
        # Solve the original linear equation in n directly for each omitted offset.
        observed = set()
        m = k + 1
        full_num = sum(i << (m - i) for i in range(1, m + 1))
        full_den = sum(1 << (m - i) for i in range(1, m + 1))
        for j in range(1, k + 1):
            num = full_num - ((m - j) << j)
            den = (1 << m) - (full_den - (1 << j))
            n, rem = divmod(num, den)
            if not rem and n > 0:
                observed.add(j)
                shifts = [i for i in range(1, m + 1) if i != m - j]
                require(sum((n + i) << (m - i) for i in shifts) == n << m, (k, j))
            checked += 1
        require(observed == predicted, (k, predicted, observed))
    print(f"One-omission classification agrees on {checked} offset choices through k=320.")


if __name__ == "__main__":
    check_finite()
    check_one_omission()
