"""Small exact checks of the two probability laws in deletion.md."""
from fractions import Fraction as F
from math import comb


def paths(length):
    if length == 0:
        yield ()
    for step in range(1, length + 1):
        for tail in paths(length - step):
            yield (step,) + tail


def majorant(k, length):
    return F(k, k + length) * comb(2 * (k + length), length)


def time_density(k, length):
    """Mix the marginal densities of all chosen blocks in the long paths."""
    result = [F(0)] * length
    for path in paths(length):
        offset = 0
        mass = 1 / majorant(k, length)
        for size in path:
            mass *= F(2 * (k + offset), length - offset)
            offset += size
        offset = 0
        density = {}
        for size in path:
            # Conditional on the preceding time t the new time is t
            # times a beta(c,1) variable. Key i denotes the power s^(i-1).
            c = length - offset
            if not density:
                density[c] = F(c)
            else:
                density = {i: F(c, c - i) * v for i, v in density.items()}
                density[c] = -sum(density.values())
            weight = sum(2 * (k + offset + j) + 1 for j in range(size))
            for i, v in density.items():
                result[i - 1] += mass * v * weight / (length * (2 * k + length))
            offset += size
    return result


def at_vertex(k, short, ones):
    """Restore every possible deletion at the vertex with 'ones' leading ones."""
    length = 1 + sum(short)
    value = F(0)
    for i in range(ones):
        ratio = F(1)
        b = k
        for index, size in enumerate(short):
            if index == i:
                ratio *= sum(b + j + F(1, 2) for j in range(size + 1))
            if index > i:
                ratio *= F(b + 1, b)
            b += size
        value += ratio
    b = k + sum(short[:ones])
    ratio = 2 * b * (b + F(1, 2))
    for size in short[ones:]:
        ratio *= F(b + 1, b)
        b += size
    z = length * (k + F(length, 2))
    return (value + ratio) * majorant(k, length - 1) / (z * majorant(k, length))


def check():
    total = 0
    for k in (1, 2, 3, 9):
        for length in range(1, 10):
            assert time_density(k, length) == [1] + [0] * (length - 1)
            j = k + length - 1
            best = 0
            for short in paths(length - 1):
                values = [at_vertex(k, short, i) for i in range(len(short) + 1)]
                assert all(x < y for x, y in zip(values, values[1:]))
                total += len(values)
                best = max(best, values[-1])
            assert best == 1 + F(2 * (length - 1), 2 * j + 1)
    print(f"Checked 36 time densities and {total} density ratios at vertices.")


if __name__ == "__main__":
    check()
