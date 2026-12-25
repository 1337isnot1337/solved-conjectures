"""Exact check of the sharp example for the middle-point bound (Erdős 107)."""

from itertools import combinations


def example():
    template = [(0, 0), (1, 2), (2, 3), (3, 30), (4, 31), (5, 33)]
    layers = [template[:1], template[3:], template, template, template[:3], template[:1]]
    points = [(0, -1, 0), (-1, 0, 0)]
    for i, layer in enumerate(layers, 1):
        for dx, dy in layer:
            points.append((10000 * i + dx, 10000 * (7 - i) ** 2 + dy, 1))
    return points


def det(a, b, c):
    x, y, z = a
    u, v, w = b
    r, s, t = c
    return x * (v*t - w*s) + y * (w*r - u*t) + z * (u*s - v*r)


def check(points):
    # All lifts belong to one affine chart, so signs test support there.
    if any(500000*z - x - y <= 0 for x, y, z in points):
        raise ValueError("point outside the specified chart")
    sign = {}
    for i, j, k in combinations(range(len(points)), 3):
        d = det(points[i], points[j], points[k])
        if not d:
            raise ValueError(f"collinear triple {(i, j, k)}")
        for a, b, c in ((i, j, k), (j, k, i), (k, i, j)):
            sign[a, b, c] = d > 0
            sign[b, a, c] = d < 0

    def convex(ids):
        # Each hull edge has the other points strictly on one side.
        hull = set()
        for i, j in combinations(ids, 2):
            sides = {sign[i, j, k] for k in ids if k != i and k != j}
            if len(sides) == 1:
                hull.update((i, j))
        return len(hull) == len(ids)

    ordinary = range(2, len(points))
    middle = {j for i, j, k in combinations(ordinary, 3)
              if points[i][0] < points[j][0] < points[k][0]
              and points[i][1] > points[j][1] > points[k][1]}
    if len(ordinary) != 20 or len(middle) != 18:
        raise ValueError("incorrect witness size")
    counts = []
    for size in range(3):
        count = 0
        for anchors in combinations((0, 1), size):
            for rest in combinations(ordinary, 7 - 2*size):
                if convex(anchors + rest):
                    raise ValueError(f"convex selection {anchors + rest}")
                count += 1
        counts.append(count)
    print(f"ordinary {len(ordinary)}, middle {len(middle)}")
    print(f"weight-seven selections by anchor count {counts}, total {sum(counts)}")


if __name__ == "__main__":
    check(example())
