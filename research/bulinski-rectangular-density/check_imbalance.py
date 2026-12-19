"""Check the two-row theorem on small boxes with integer arithmetic."""

from math import lcm


def check(n):
    full = (1 << n) - 1
    scale = 2 * lcm(*range(1, n + 1))
    masks = range(1 << n)
    sets = [(u, v) for u in range(1, 1 << n, 2) for v in masks]
    sums = [[0] * (1 << n) for _ in masks]
    for x in masks:
        for i in range(n):
            if x >> i & 1:
                for y in masks:
                    sums[x][y] |= y << i & full

    def add(a, b):
        x, y = a
        u, v = b
        return sums[x][u], sums[y][u] | sums[x][v]

    prefixes = range(1, n + 1)
    counts = [[(x & ((1 << j) - 1)).bit_count() * scale // j for j in prefixes]
              for x in masks]
    rho = list(map(min, counts))
    sigma = {(x, y): min(rho[x], min((i + j) // 2
                                     for i, j in zip(counts[x], counts[y])))
             for x, y in sets}
    tests = matches = beyond = 0
    for b in sets:
        powers = [(1, 0), b]
        for k in range(2, 6):
            u, v = add(powers[-1], b)
            powers.append((u, v))
            gamma = min(rho[u], (rho[u] + rho[v]) // 2)
            beta = sigma[u, v]
            if not min(rho[u], rho[v]) <= gamma <= beta:
                raise ArithmeticError((n, b, k, "input"))
            for r in range(1, k):
                for a in sets:
                    alpha = sigma[a]
                    if sigma[add(a, powers[r])] ** k < alpha ** (k - r) * gamma ** r:
                        raise ArithmeticError((n, a, b, k, r))
                    tests += 1
                    if gamma == beta:
                        matches += 1
                        if (min(rho[u], rho[v]) < beta and
                                beta ** (k - r) > 2 ** k * alpha ** (k - r)):
                            beyond += 1
    print(f"width {n}: {tests} tests, {matches} exact inputs, "
          f"{beyond} exact beyond the earlier row and ratio criteria")


if __name__ == "__main__":
    for width in range(1, 6):
        check(width)
