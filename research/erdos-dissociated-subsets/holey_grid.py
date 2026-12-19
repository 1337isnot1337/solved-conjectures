"""Check the finite column inequalities in HOLEY-GRID.md with Python integers."""

from itertools import combinations
from math import comb


def affine(points):
    """No two different subsets of the same size have equal sums."""
    for size in range(2, len(points) // 2 + 1):
        sums = {sum(part) for part in combinations(points, size)}
        if len(sums) != comb(len(points), size):
            return False
    return True


def candidates(height, order, slack):
    """Yield a sufficient family. There is no need to prove exhaustiveness."""
    size = 5 + order
    # Build sets downwards from a provisional maximum of zero. An increase
    # of gap i costs min(size-i, order+i) at the optimizing pivot.
    def visit(offsets, cost):
        i = len(offsets)
        if i == size:
            for top in range(offsets[-1], height):
                if order * top >= cost + slack:
                    yield tuple(top - x for x in offsets)
            return
        weight = min(size - i, order + i)
        for new in range(offsets[-1] + 1, height):
            total = cost + weight * (new - offsets[-1])
            if total + slack > order * (height - 1):
                break
            extended = offsets + (new,)
            if affine(extended):
                yield from visit(extended, total)

    yield from visit((0,), 0)


def verify(height, order, slack, target):
    # Bit i represents the i-th template. A pivot is available when at
    # least one of its templates survives all the prescribed deletions.
    forbidden = [0] * height
    pivot = [0] * height
    count = 0
    for points in candidates(height, order, slack):
        if not (len(set(points)) == len(points) == 5 + order
                and all(0 <= x < height for x in points) and affine(points)):
            raise ValueError(points)
        bit = 1 << count
        for r in points:
            forbidden[r] |= bit
            if sum(abs(x - r) for x in points) + slack <= order * r:
                pivot[r] |= bit
        count += 1

    possible = [mask for mask in pivot if mask]
    keep = [~mask for mask in forbidden]
    visited = [0] * ((target + 1) // 2)

    def test(holes, surviving):
        depth = len(holes)
        visited[depth] += 1
        need = target - 2 * depth
        for mask in possible:
            if surviving & mask:
                need -= 1
                if need == 0:
                    break
        if need:
            raise ValueError((height, holes, "short by", need))
        if depth + 1 < len(visited):
            start = holes[-1] + 1 if holes else 0
            for row in range(start, height):
                test(holes + (row,), surviving & keep[row])

    test((), (1 << count) - 1)
    if visited != [comb(height, j) for j in range(len(visited))]:
        raise ValueError(visited)
    print(f"{height} rows, order {order}, {count} templates, "
          f"{sum(visited)} deletion sets, G + 2H >= {target}")


if __name__ == "__main__":
    verify(37, 1, 0, 11)
    verify(37, 2, 4, 16)
