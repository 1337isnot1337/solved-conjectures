"""Finite arithmetic in the ternary character bound. Standard Python only."""

from itertools import combinations_with_replacement


def score(n, m, b, r):
    """The score at a site of color class size m on r rainbow lines."""
    k = [1, 0, 0, 0, 0]
    for j in range(7):
        for i in range(4, 0, -1):
            k[i] += (-1 if j < r else 2) * k[i - 1]

    h = 154 - b
    x = 3 * m - 99
    s = sum((3 * a - 99) ** 2 for a in n) // 6
    q = s - 99 - 9 * h
    t = 3 * h - k[1]
    u = x - 2 * (1 + k[1])
    v = 2 * s - 2 * x * (1 + k[1]) + 2 * (1 + k[1]) ** 2
    w = u * u - v
    p = 8 if m == 99 else -int(r == 0 and m == 51)
    return (
        67754831 * p + 2003 * h * q + 2383 * (9 * h * h - 462)
        + 41028 * t + 4340 * (w * k[1] - 336)
        + 7541 * u * k[2] + 352 * (v * k[2] - 168) + 549 * t * u * k[2]
        + (28498 * u + 2004 * w + 235 * t * u + 17106 * h
           + 7300 * x + 949 * (x * x - 2 * s) + 864 * x * h) * k[3]
        + 3206 * u * k[4]
    )


def histograms(m, b, u, j=7):
    """Integer histograms of r in 0..j with moments m,b,u."""
    if min(m, b, u) < 0 or b > j * m or u > j * b or m * u < b * b:
        return
    if j == 2:
        if (u - b) % 2:
            return
        n2 = (u - b) // 2
        n1 = b - 2 * n2
        n0 = m - n2 - n1
        if min(n0, n1, n2) >= 0:
            yield (n0, n1, n2)
        return
    for c in range(m + 1):
        for prev in histograms(m - c, b - c * j, u - c * j * j, j - 1):
            yield prev + (c,)


def upper(n, b):
    total = (sum(m * m for m in n) - 99 ** 2) // 3 + 29 * b
    squares = [2 * m * m - 198 * m + 58 * b - total for m in n]
    if any(u % 3 or m * u < 3 * b * b or u > 21 * b for m, u in zip(n, squares)):
        return None
    bound = 0
    count = 0
    for i, m in enumerate(n):
        a, c = n[(i + 1) % 3], n[(i + 2) % 3]
        free = (a == c and a in (24, 27, 30, 33)
                and (a != 24 or b == 144) and b <= 420 - 8 * a)
        values = [score(n, m, b, r) for r in range(8)]
        scores = [sum(x * y for x, y in zip(hist, values))
                  for hist in histograms(m, b, squares[i] // 3) if free or not hist[0]]
        if not scores:
            return None
        count += len(scores)
        bound += max(scores)
    return bound, count


def main():
    bounds = {}
    count = 0
    for n in combinations_with_replacement(range(3, 99, 3), 3):
        if sum(n) != 99:
            continue
        for b in range(3, 7 * min(n) + 1, 3):
            result = upper(n, b)
            if result is not None:
                bounds[n, b] = result[0]
                count += result[1]
    trivial = 99 * score((99, 0, 0), 99, 0, 0)
    worst = max(bounds.values())
    print(len(bounds), "profiles,", count, "class histograms")
    print("Worst profiles", [x for x in bounds if bounds[x] == worst])
    print("Trivial, worst nontrivial, aggregate", trivial, worst, trivial + (3 ** 10 - 1) * worst)
    assert worst < 0 and trivial + (3 ** 10 - 1) * worst < 0


if __name__ == "__main__":
    main()
