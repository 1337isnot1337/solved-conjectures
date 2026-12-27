"""Exact finite checks of local versus global axis exemptions."""

from collections import Counter, defaultdict
from itertools import combinations
from math import gcd

from check_four_grids import add, grids, multiply, norm, require, squared_distance


def bisector(p, q):
    a, b = p[0] - q[0], p[1] - q[1]
    factor = gcd(a, b)
    if a < 0 or (a == 0 and b < 0):
        factor = -factor
    # Primitive normal, then twice the offset. The normal divides the norm difference.
    return (a // factor, b // factor), (norm(p) - norm(q)) // factor


def check(q):
    sites, copies, groups = [], [], []
    sizes = [2 ** (q - j) for j in range(q)]
    rotations = [(65, 0), (39, 52), (25, 60)]
    for j, m in enumerate(sizes):
        points, _ = grids(m)
        offset = (j * 10**27, j * j * 10**28)
        sites.extend(add(multiply(rotations[j], p), offset) for p in points)
        copies.extend([j] * len(points))
        groups.extend("X" * (m*m) + "Y" * (m*m) + "V" * (m*(2*m-1)) + "Z" * ((2*m-1)**2))
    require(len(set(sites)) == len(sites) == len(groups), "size and separation")
    full, remaining = Counter(), Counter()
    axes = defaultdict(Counter)
    for i, pin in enumerate(sites):
        radii = defaultdict(list)
        for k, site in enumerate(sites):
            if k != i:
                radii[squared_distance(pin, site)].append(k)
        local = set()
        for bases in radii.values():
            require(len(bases) <= 3, "local cap")
            if len(bases) >= 2:
                require(all(copies[k] == copies[i] for k in bases), "external tie")
            if len(bases) == 3:
                require(groups[i] == "X" and "".join(groups[k] for k in bases) == "YVZ",
                        "classification")
                full[copies[i]] += 1
                for k, l in combinations(bases, 2):
                    axis = bisector(sites[k], sites[l])
                    axes[axis][k, l] += 1
                    if groups[k] + groups[l] == "YZ":
                        remaining[k, l] += 1
                    else:
                        local.add(axis)
        require(len(local) == (2 if groups[i] == "X" else 0), "two local axes")
    require(all(full[j] == m**4 for j, m in enumerate(sizes)), "full-class counts")
    require(max(remaining.values()) == 1, "residual zero with K=1, B=0")

    # K=1, B=2. Optimize first over nominations per axis, then over D directions.
    costs = Counter()
    for (direction, _), pairs in axes.items():
        counts = sorted(pairs.values(), reverse=True)
        costs[direction] += sum(count - 1 for count in counts[2:])
    ranked = sorted(costs.values(), reverse=True)
    residuals = [sum(ranked[d:]) for d in range(q)]
    for d, m in enumerate(sizes):
        require(residuals[d] >= m * (m*m - 2) * (m - 1), "global lower bound")
    print(f"copies={q}, n={len(sites)}, classes={sum(full.values())}, "
          f"local residual=0, global residuals for D=0,...,{q-1}: {residuals}")


if __name__ == "__main__":
    for copies_count in (1, 2, 3):
        check(copies_count)
