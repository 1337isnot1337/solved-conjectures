"""Exact certificate for repeated-common.md. Standard library, Python 3.10+."""

from math import lcm


def check(condition, *where):
    if not condition:
        raise ArithmeticError(where)


def gaussian(b, n):
    """Direct product formula, truncated after degree b*n."""
    a = [1] + [0] * (b * n)
    for i in range(1, b + 1):
        for k in range(i, len(a)):
            a[k] += a[k - i]
        for k in range(len(a) - 1, n + i - 1, -1):
            a[k] -= a[k - n - i]
    return a


def check_short_widths():
    count = 0
    for m in range(6, 10):
        for j in range(1, 100 // m + 1):
            n = m * j
            a = gaussian(m - 1, n)
            for s in range(m * (j % 2), n + 1, 2 * m):
                p = [x + y for x, y in zip(a + [0] * s, [0] * s + a)]
                if (m, j, s) == (7, 2, 14):
                    # Also include the entire j=1 factor.
                    c = gaussian(6, 7)
                    q = [x + y for x, y in zip(c + [0] * 7, [0] * 7 + c)]
                    h = [0] * (len(p) + len(q) - 1)
                    for i, x in enumerate(p):
                        for k, y in enumerate(q):
                            h[i + k] += x * y
                    p = h
                check(p == p[::-1], m, j, s)
                check(all(p[k - 1] <= p[k] for k in range(1, (len(p) + 1) // 2)),
                      m, j, s)
                count += 1
    print(f"Short widths, including one paired product: {count}")


def tables(b, e, limit):
    """P_i from the proof, with the sign (-1)^i included."""
    a = [1] + [0] * limit
    for d in range(1, b + 1):
        if d != e:
            for k in range(d, limit + 1):
                a[k] += a[k - d]
    p = [a] + [[0] * (limit + 1) for _ in range((b - 1) // 2)]
    for d in range(1, b + 1):
        for i in range(min(d, len(p) - 1), 0, -1):
            for k in range(d, limit + 1):
                p[i][k] -= p[i - 1][k - d]
    return p


def differences(values):
    return [b - a for a, b in zip(values, values[1:])]


def certify(b, e, step):
    # step=0 denotes the reflected comparison.
    period = lcm(*range(1, b + 1))
    small = 4 if b == 3 else lcm(*range(1, b // 2 + 1))
    stride = 2 if b % 2 or b == 4 else 1
    offset = e + 2 * step + b % 2
    degree = b - 3
    limit = 2 * b * (period + b * small + 10)
    p = tables(b, e, limit)

    def h(n, v):
        k = b * n // 2 - v
        total = 0
        for row in p:
            if k < 0:
                break
            total += row[k]
            k -= n
        return total

    def value(v, z):
        n = 2 * v + offset + stride * z
        w = v + step if step else n - e - v
        return h(n, w) - h(n, v)

    def allowed(v, z):
        if b != 3:
            return True
        n = 2 * v + offset + stride * z
        return n % 4 == 0 and (step != 1 or v % 2 == 1)

    coefficients = 0
    for x, y in ((period, 0), (0, period)):
        for v in range(small):
            for z in range(small):
                if not allowed(v, z):
                    continue
                # Total degree at most b-3. Row j samples at z+j*small.
                samples = []
                for j in range(degree + 1):
                    w = z + j * small
                    samples.append([
                        value(v + i * small + x, w + y) - value(v + i * small, w)
                        for i in range(degree - j + 1)
                    ])
                for i in range(degree + 1):
                    column = [row[0] for row in samples]
                    for j in range(len(column)):
                        check(column[0] >= 0, "Newton", b, e, step, x, y, v, z, i, j)
                        coefficients += 1
                        column = differences(column)
                    samples = [differences(row) for row in samples[:-1]]

    cells = exceptions = 0
    for v in range(period):
        for z in range(period):
            if not allowed(v, z):
                continue
            cells += 1
            if value(v, z) < 0:
                n = 2 * v + offset + stride * z
                check(b >= 5 and n <= 100, "base", b, e, step, v, z, n)
                check(value(v + period, z) >= 0 and value(v, z + period) >= 0,
                      "neighbors", b, e, step, v, z)
                exceptions += 1
    return cells, exceptions, coefficients


if __name__ == "__main__":
    check_short_widths()
    totals = [0, 0, 0]
    for b in range(3, 9):
        for e in ((1, 2) if b == 4 else (1,)):
            for step in {3: (0, 1, 2, 3), 4: (0, 2)}.get(b, (0, 1)):
                result = certify(b, e, step)
                print(f"b={b} e={e} step={step}: {result}", flush=True)
                totals = [x + y for x, y in zip(totals, result)]
    print("Base cells, small exceptions, Newton coefficients:", *totals)
