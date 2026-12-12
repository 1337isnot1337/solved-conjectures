"""Exact small tests of the endpoint cut and the two sets it controls."""

from itertools import product


def require(test, *data):
    if not test:
        raise AssertionError(data)


def powers(shape, top):
    """Return bit masks of repeated sums, allowing repeated summands."""
    group = tuple(product(*(range(d) for d in shape)))
    index = {x: i for i, x in enumerate(group)}
    n = len(group)
    shift = []
    for x in group:
        row = [0]
        bits = [1 << index[tuple((a + b) % d for a, b, d in zip(x, y, shape))]
                for y in group]
        for s in range(1, 1 << n):
            row.append(row[s & (s - 1)] | bits[(s & -s).bit_length() - 1])
        shift.append(row)

    def add(left, right):
        result = 0
        while left:
            result |= shift[(left & -left).bit_length() - 1][right]
            left &= left - 1
        return result

    table = [None, list(range(1 << n))]
    for _ in range(2, top + 1):
        table.append([add(a, prev) for a, prev in enumerate(table[-1])])
    return n, add, table


def check(shape):
    n, add, table = powers(shape, 9)
    cases = cuts = 0
    for k in range(4, 10):
        j = k // 2
        for a in range(1, 1 << n):
            qa = table[j][a]
            whole = table[k][a]
            via = table[k - 1][a]
            endpoints = []
            y = a
            while True:
                r = a ^ y
                top = add(y, via)
                leftover = table[k][r]
                # Every sum either has a term in Y or uses only R.
                require((top | leftover) == whole, shape, k, a, y)
                endpoints.append((r.bit_count(), top.bit_count(), leftover.bit_count()))
                cuts += 1
                if not y:
                    break
                y = (y - 1) & a
            for num, den in ((1, 1), (4, 3), (3, 2), (2, 1), (3, 1)):
                # Multiply the cut weights at levels 0, j-1 and k-1 by num^(k-1).
                base, last = num ** (k - 1), den ** (k - 1)
                middle = qa.bit_count() * num ** (k - j) * den ** (j - 1)
                cost, rsize, high, low = min(
                    (u * base + v * last, u, v, w) for u, v, w in endpoints
                )
                require(cost <= middle, shape, k, a, num, den, cost, middle)
                require(rsize * base <= middle and high * last <= middle)
                require(whole.bit_count() <= high + low)
                if 4 * whole.bit_count() >= 3 * n and 4 * middle <= n * last:
                    require(2 * low >= n, shape, k, a)
                cases += 1
    return cases, cuts


def main():
    groups = [(d,) for d in range(2, 11)] + [(2, 2), (2, 4), (2, 2, 2), (3, 3)]
    total = [check(g) for g in groups]
    print(f"{len(groups)} groups, {sum(c for c, _ in total)} weighted minima, "
          f"{sum(z for _, z in total)} endpoint decompositions")


if __name__ == "__main__":
    main()
