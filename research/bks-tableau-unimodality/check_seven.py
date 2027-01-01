"""Cross-check seven cells below the first row by exact finite calculations.

Run with Python 3.12 and assertions enabled. The Lean proof of the
unbounded result does not use this program or its output.
"""

from collections import Counter
from functools import cache
from math import factorial, prod

from check_thin import exceptional, hooks, partitions, transpose


def full_product(shape):
    """First count all hook multiplicities, then cancel equal factors."""
    h = hooks(shape)
    n = sum(shape)
    powers = Counter(range(1, n + 1))
    powers.subtract(h)
    degree = sum(k * v for k, v in powers.items())
    f = [1] + [0] * degree
    for step, power in powers.items():
        for _ in range(abs(power)):
            if power > 0:
                for j in range(degree, step - 1, -1):
                    f[j] -= f[j - step]
            else:
                for j in range(step, degree + 1):
                    f[j] += f[j - step]
    assert f == f[::-1] and min(f) >= 0
    assert prod(h) * sum(f) == factorial(n)
    return f


@cache
def by_last_row(shape):
    """Count by the row of the final entry and the unshifted major index."""
    if not shape:
        return {(0, 0): 1}
    out = Counter()
    for i, width in enumerate(shape):
        if i + 1 < len(shape) and width == shape[i + 1]:
            continue
        row = (width - 1,) if width > 1 else ()
        sub = shape[:i] + row + shape[i + 1:]
        for (j, k), count in by_last_row(sub).items():
            out[i, k + (sum(sub) if j < i else 0)] += count
    return out


def corner_counts(shape):
    counts = Counter()
    for (_, k), a in by_last_row(shape).items():
        counts[k] += a
    assert min(counts) == sum(i * a for i, a in enumerate(shape))
    return [counts[i] for i in range(min(counts), max(counts) + 1)]


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that all comparisons are checked.")
    shapes = comparisons = direct = exceptions = strict = 0
    short = short_steps = stalled = 0
    falls = Counter()
    for t in partitions(7, 7):
        for length in range(t[0], 301):
            shape = (length,) + t
            f = full_product(shape)
            if sum(shape) <= 24:
                assert corner_counts(shape) == f, shape
                direct += 1
            shapes += 1
            mid = (len(f) - 1) // 2
            comparisons += mid
            if mid:
                assert f[1] == len(set(shape)) - 1, shape
            nonrises = [(i, f[i - 1] - f[i]) for i in range(2, mid + 1)
                        if f[i] <= f[i - 1]]
            if length >= 16:
                assert (f[1] == f[0]) == (t in ((7,), (1,) * 7)), shape
                assert not nonrises, shape
                strict += mid - 1
            else:
                short += 1
                short_steps += mid
                if nonrises:
                    print(shape, "non-increases after step one", nonrises)
                    falls.update(value for _, value in nonrises)
                    stalled += 1
            if shape == (15, 7):
                assert len(f) == 99 and f[48] == f[49] == 2721
            drops = [i for i in range(1, mid + 1) if f[i] < f[i - 1]]
            assert bool(drops) == (exceptional(shape) or exceptional(transpose(shape))), shape
            if drops:
                exceptions += 1
    assert (short, short_steps, stalled) == (186, 5975, 27)
    assert falls == {0: 38, 1: 8, 2: 2, 3: 1}
    print(short, "short shapes", short_steps, "comparisons",
          stalled, "with later ties or drops", dict(sorted(falls.items())))
    print(shapes, "shapes", comparisons, "comparisons",
          direct, "corner recursions", exceptions, "exceptions",
          strict, "strict comparisons")


if __name__ == "__main__":
    main()
