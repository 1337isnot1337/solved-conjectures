"""Finite checks for the rectangular-density counterexample (standard library)."""

from fractions import Fraction


def triangular(t):
    t = max(0, t)
    return t * (t + 1) // 2


def in_strip(x, y, n, w):
    return min(x, y) >= n // 4 and n - w < x + y <= n


def check_rectangles(n, w):
    # Accumulate the actual counts by columns, then by rows within each prefix.
    strip = [0] * (n + 1)
    triangle = [0] * (n + 1)
    loss = [0] * (n + 1)
    for u in range(1, n + 1):
        d = f = removed = 0
        for v in range(1, n + 1):
            empty = in_strip(u, v, n, w)
            fill = u + v > n
            strip[v] += empty
            triangle[v] += fill
            loss[v] += (empty and u % 2 == 0) - (fill and u % 2 == 1)
            d += strip[v]
            f += triangle[v]
            removed += loss[v]
            s = u + v - n
            assert f == triangular(s)
            assert d - f <= triangular(s + w) - 2 * triangular(s) <= w * w
            assert 2 * removed <= d - f + 2 * v
            assert 2 * removed <= w * w + 2 * n


def check_two_stages():
    # Enlarge the relative width to leave a nonempty inner strip at small n.
    m, n, w = 8, 128, 32
    points = []
    for x in range(1, n + 1):
        for y in range(1, n + 1):
            present = x % 2 == 0
            for scale, width in ((m, 1), (n, w)):
                if max(x, y) <= scale:
                    if in_strip(x, y, scale, width):
                        present = False
                    elif x + y > scale:
                        present = True
            if present:
                points.append((x, y))

    # The radix prevents carries. Bitwise OR of all translates forms A+A.
    radix = 2 * n + 1
    indices = [x * radix + y for x, y in points]
    a = sum(1 << i for i in indices)
    sums = 0
    for i in indices:
        sums |= a << i

    def represented(x, y):
        return (sums >> (x * radix + y)) & 1

    missing = 0
    for x in range(n // 4 + m, n + 1):
        for y in range(n // 4 + m, n + 1):
            if n - w + 2 * m < x + y <= n and x % 2:
                assert not represented(x, y)
                missing += 1
    assert missing > 0
    assert represented(n // 2, n // 2)
    # Opposite parity translates fill the intermediate square.
    for x in range(2 * m + 1, n // 4):
        for y in range(2 * m + 1, n // 4):
            assert represented(x, y)
    print(f"Two stages: {len(points)} points, {missing} interior exclusions.")


if __name__ == "__main__":
    sizes = (128, 256, 384, 512)
    for size in sizes:
        check_rectangles(size, size // 128)
    check_rectangles(128, 32)
    print(f"Checked {sum(n * n for n in sizes) + 128**2} anchored rectangles.")
    check_two_stages()
    eps = Fraction(1, 128)
    assert (eps - eps**2) / 4 - 16 * eps**2 == Fraction(63, 65536)
    print("The rational gap bound is 63/65536.")
