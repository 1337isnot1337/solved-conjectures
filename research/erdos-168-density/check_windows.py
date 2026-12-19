"""Finite checks of the interval and return arguments for Erdős 168(ii)."""

from itertools import product
from math import gcd

from check_bounded_runs import convergents, table


def mark_test(values, minimum):
    # Inputs are logs to base 2, so the integer cases can represent digits 2^d - 1.
    marks = []
    for start in range(len(values)):
        largest = total = 0
        for end in range(start, len(values)):
            total += values[end]
            largest = max(largest, values[end])
            if end - start + 1 >= minimum and 200 * largest < total:
                break
        else:
            marks.append(start)
    splits = 0
    pending = [(0, len(values), marks)]
    while pending:
        start, end, active = pending.pop()
        if len(active) <= minimum:
            continue
        start = active[0]
        cut = max(range(start, end), key=values.__getitem__)
        assert 200 * values[cut] >= sum(values[start:end])
        pending.append((start, cut, [i for i in active if i < cut]))
        pending.append((cut + 1, end, [i for i in active if i > cut]))
        splits += 1
    return len(marks), splits


def check_bracket(a, b, slope):
    n, d = slope
    initial = min(a[1], b[1])
    bound = max(a[1], b[1])

    def error(t):
        return n * t[1] - d * t[0]

    for step in range(3):
        assert abs(a[0] * b[1] - a[1] * b[0]) == 1
        assert error(a) * error(b) < 0
        if sum(a) % 3 == 0 or sum(b) % 3 == 0:
            u, v = a if sum(a) % 3 == 0 else b
            break
        middle = (a[0] + b[0], a[1] + b[1])
        if error(a) * error(middle) > 0:
            a = middle
        else:
            b = middle
    else:
        raise AssertionError("No exceptional endpoint")
    assert initial <= v <= 3 * bound and gcd(u, v) == 1
    assert abs(error((u, v))) * initial <= d and v % 3
    # Check the prefix directly, including the color-character sum.
    colors = [0, 0, 0]
    for i in range(1, v):
        assert i * n // d == i * u // v
        colors[(-i - i * n // d) % 3] += 1
    assert colors[0] == colors[1] and colors[2] - colors[0] == int(v % 3 == 2)
    return step


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    assert 503 * 199 > 500 * 200
    assert 1999**503 * 200**500 > 2000**503 * 199**500 * 2**3
    for values in ([1] * 451, [1 + (j & -j).bit_length() for j in range(1, 661)],
                   [2 ** (j & -j).bit_length() for j in range(1, 661)]):
        print("marks and recursive splits", mark_test(values, 4))
    counts = [0, 0, 0]
    for tail in product(range(1, 6), repeat=3):
        conv = convergents([1, 1, 1, 2, 2, 2, *tail, 1, 1, 1, 1])
        for i in range(3, 8):
            counts[check_bracket(conv[i], conv[i + 1], conv[-1])] += 1
    assert all(counts)
    print("brackets needing zero, one or two mediants", counts)
    for flag in (0, 1):
        table(flag)
