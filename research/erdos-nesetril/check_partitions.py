"""Exact finite checks for the Erdős 149 switching-tree bounds. Python 3.10+."""

from fractions import Fraction as F
from itertools import product
from math import ceil


def require(value, context):
    if not value:
        raise AssertionError(context)


def palettes(d):
    threshold = 9 * d * d // 2 - 2 * d
    k = (threshold + 2) // 3
    if 2 * (3 * k // 2) < threshold:
        k += 1
    second = F(2237, 1000) * d * d - F(d, 7) - F(2, 3)
    j = (2 * ceil(second) + 2) // 3
    require(2 * (3 * (k - 1) // 2) < threshold <= 2 * (3 * k // 2), d)
    require(3 * (j - 1) // 2 < second <= 3 * j // 2, d)
    return k, j


def scalars():
    require([palettes(d)[0] for d in range(5, 11)] == [34, 50, 69, 91, 116, 144], "table")
    c = F(289, 5000)
    require(F(17, 50) ** 2 / 2 == c, "trace")
    require(F(9, 20) * (F(1, 12) + F(8, 25) ** 2 * F(9, 20)) >= c, "witness")
    for d in range(5, 1275):
        k, j = palettes(d)
        m = 2 * d * (d - 1)
        b = F(5 * d * d, 2) - 1
        s = 3 * k // 2 - F(1, 3)
        r = s - m
        require(k < m < s < b, d)
        if 2 * r < b - m:
            require(b - m - 2 * r == F(1, 6), d)
            n = 2 * r // 1 + 1
            slope = (b - m) * (b - k) / (r * (s - k))
            offset = (b - s) / (r * (s - k))
            require(slope - offset * n <= 2, d)
            for z in {k, m, (k + m) // 2}:
                require(1 / (s - z) <= slope / (b - z) - offset, (d, z))
        h = F(2 * d - 1, d * d)
        a = F(237, 1000) - F(1, 7 * d)
        rho = (a + h) * (1 + 2 * h) / (1 - 2 * a)
        require(3 * j // 2 - F(1, 3) >= (2 + a) * d * d - 1, d)
        require(rho > F(9, 20) and c * rho > F(1, 2) - 2 * a, d)


def labels():
    # Test the charging inequality on the shortest nontriangle cycle.
    count = 0
    for masses in product(range(1, 8), repeat=5):
        if any(x + y > 8 for x, y in zip(masses, masses[1:] + masses[:1])):
            continue
        excess = max(0, sum(masses) - 16)
        charge = sum(min(4, x) for x in masses[1:]) - min(4, sum(masses[1:]))
        require(3 * excess <= charge, masses)
        count += 1
    return count


def weighted_examples():
    # Use all nonempty subsets of the five-cycle as possible clique supports.
    # Attach one leaf at each vertex to include many non-clique edges in the host.
    host = {tuple(sorted((i, (i + 1) % 5))) for i in range(5)}
    host.update((i, i + 5) for i in range(5))
    core = sorted(e for e in host if max(e) < 5)
    neighbors = [{y for y in range(10) if tuple(sorted((x, y))) in host} for x in range(10)]
    d = max(map(len, neighbors))
    count = 0
    for nums in product(range(3), repeat=5):
        weights = {e: F(n, 2) for e, n in zip(core, nums) if n}
        if not weights:
            continue
        p = sum(weights.values())
        rho = p / (d * d)
        variance = loss = 0
        for e, wt in weights.items():
            u, v = e
            support = neighbors[u] | neighbors[v]
            closed = sum(x in support or y in support for x, y in host)
            loss += wt * (2 - F(closed, d * d)) / p
            first = wt / 2
            for f, other in weights.items():
                if f == e:
                    continue
                lo, hi = sorted((e, f))
                a, b = next((a, b) for a in lo for b in hi if b in neighbors[a])
                first += other * ((a if lo == e else b) == u)
            variance += wt / p * (first / p - F(1, 2)) ** 2
        require(loss >= rho ** 2 * (F(1, 12) + variance), nums)
        # Equivalent to 8*loss >= max(sqrt(rho)-sqrt(variance), 0)^2.
        if rho > variance:
            require(max(0, rho + variance - 8 * loss) ** 2 <= 4 * rho * variance, nums)
        count += 1
    return count


if __name__ == "__main__":
    scalars()
    print("Checked degrees 5 through 1274,", labels(), "label vectors and",
          weighted_examples(), "weighted examples.")
