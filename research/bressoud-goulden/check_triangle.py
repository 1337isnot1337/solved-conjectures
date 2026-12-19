"""Exact checks for triangle.md. Python 3.10+ with no additional packages."""

from functools import cache
from itertools import combinations_with_replacement
from math import comb


def threshold(m):
    """First width covered by Smara, Propositions 4.3 and 5.1."""
    if 9 <= m <= 14:
        return (161, 237, 1089, 756, 624, 490)[m - 9]
    if 15 <= m <= 17:
        return 24 * m
    if 18 <= m <= 35:
        return 15 * m
    raise ValueError(m)


def check_rectangles():
    # Encode a coefficient vector as the digits of an integer in base
    # 256**width. Every coefficient is at most the sum of all coefficients.
    last = 35
    stop = max(threshold(m) for m in range(9, last + 1))
    width = (comb(stop + last, last).bit_length() + 7) // 8
    bits = 8 * width
    needed = [max(threshold(k) for k in range(max(9, m), last + 1))
              for m in range(last + 1)]
    gaussian = [1] * (last + 1)
    boxes = shifts = comparisons = 0
    for n in range(1, stop):
        for m in range(1, last + 1):
            if n >= needed[m]:
                break
            # G(m,n) = G(m,n-1) + q**n G(m-1,n), row m-1 already updated.
            gaussian[m] += gaussian[m - 1] << (n * bits)
            if m < 9 or m > n or n >= threshold(m):
                continue
            degree = m * n
            top = (degree + 1) // 2
            low = degree - n - top
            # Read coefficients indexed low-1 through top inclusive.
            count = top - low + 2
            data = (gaussian[m] >> ((low - 1) * bits)) & ((1 << (count * bits)) - 1)
            raw = data.to_bytes(count * width, "little")
            g = [int.from_bytes(raw[i:i + width], "little")
                 for i in range(0, len(raw), width)]
            h = [b - a for a, b in zip(g, g[1:])]
            for p in range(low, top):
                r = max(p + 1, degree - n - p)
                if h[p - low] < h[r - low]:
                    raise ArithmeticError((m, n, p, r))
                comparisons += 1
            boxes += 1
            shifts += n + 1
    print(boxes, "rectangles,", shifts, "positive shifts,", comparisons, "comparisons")


@cache
def box(m, n):
    """Ordinary coefficient computation for the small triangle tests."""
    if not m or not n:
        return (1,)
    result = list(box(m, n - 1)) + [0] * m
    for i, c in enumerate(box(m - 1, n)):
        result[i + n] += c
    return tuple(result)


def times(f, g):
    result = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            result[i + j] += x * y
    return result


def blocks(a, b, c):
    for i, j, k in ((a, b, c), (b, c, a), (c, a, b)):
        yield j, k, times(box(i - 1, j + k), box(j, k))


def check_triangles():
    count = 0
    for a, b, c in combinations_with_replacement(range(5, 10), 3):
        degree = a * b + b * c + c * a
        for j, k, block in blocks(a, b, c):
            f = [0] * (degree + 1)
            for shift in (j, k):
                for t, value in enumerate(block):
                    f[t + shift] += value
            if f != f[::-1] or any(f[t - 1] > f[t] for t in range(1, degree // 2 + 1)):
                raise ArithmeticError((a, b, c, j, k))
            count += 1
    print(count, "symmetric blocks on triples with all counts from 5 to 9")


def check_imported_arithmetic():
    """Recheck the small finite data cited in Caleshu's counts 3 and 4."""
    values = []
    for b, c in combinations_with_replacement((3, 5, 7), 2):
        center = (3 * (b + c) + b * c) // 2
        f = [0] * (2 * center + 2)
        for j, _, block in blocks(3, b, c):
            for t, value in enumerate(block):
                f[t + j] += value
        values.append((min(f[t] - f[t - 1] for t in range(3, center + 1)), f[center]))
    if values != [(3, 168), (2, 680), (2, 1981), (1, 4088), (1, 16493), (1, 87947)]:
        raise ArithmeticError(values)

    parts = [1] + [0] * 100
    for size in (2, 3, 4):
        for k in range(size, len(parts)):
            parts[k] += parts[k - size]

    def p(t):
        return parts[t] if t >= 0 else 0

    def term(t, j):
        return p(2 * t + j - 4) - p(t) - p(t - 5) - p(t - 6) - p(t - 7)

    for j, (low, slope) in enumerate(zip((1, -1, 3, 1, 4, 2, 6), (2, 0, 4, 2, 6, 4, 8))):
        entries = []
        for t in range(7, 19):
            if (t + j) % 2 == 0:
                continue
            initial = term(t, j)
            entries.append(initial)
            if any(term(t + 12 * u, j) != initial + slope * u for u in (1, 2)):
                raise ArithmeticError((t, j))
        if min(entries) != low or (j == 1 and max(entries) != low):
            raise ArithmeticError((j, entries))
    if [term(t, 9 - t) for t in range(7)] != [0, 3, 1, 3, 1, 3, 0]:
        raise ArithmeticError("small residues")
    if (term(5, 6), term(6, 5)) != (5, 1):
        raise ArithmeticError("last two residues")
    print("Imported six triples and residue table match")


if __name__ == "__main__":
    check_rectangles()
    check_triangles()
    check_imported_arithmetic()
