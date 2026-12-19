"""Exact small checks of the repeated-diagonal count and both normalizations."""

from itertools import permutations, product


def transpose(a):
    return tuple(zip(*a))


def multiply(a, b):
    return tuple(tuple(sum(x * y for x, y in zip(r, c)) for c in transpose(b)) for r in a)


def inner(a, b):
    return sum(x * y for r, s in zip(a, b) for x, y in zip(r, s))


def difference(a, b):
    return tuple(tuple(x - y for x, y in zip(r, s)) for r, s in zip(a, b))


def check(slices):
    n, s = len(slices[0]), len(slices)
    indices = range(n)
    a = tuple(tuple(sum(c[i][j] for c in slices) for j in indices) for i in indices)
    # The 7-variable sum, with the two free colors already summed out.
    h = sum(c[i][j] * c[u][v] * a[i][v] * a[u][j]
            for c in slices for i, u, j, v in product(indices, repeat=4))
    bterm = correction = defect = 0
    for c in slices:
        bterm += inner(multiply(c, c), multiply(a, a))
        comm = difference(multiply(c, transpose(a)), multiply(transpose(a), c))
        correction += inner(comm, transpose(comm))
        defect += inner(comm, comm)
    if 2 * (h - bterm) != correction or abs(correction) > defect:
        raise ValueError("trace identity")
    if defect == 0:
        # h/(n^4 s^3) >= (sum A/(n^2 s))^5, using the unnormalized sum a.
        if h * n**6 * s**2 < sum(map(sum, a))**5:
            raise ValueError("density bound")
        if n == 2:
            # The Perron root of a is (t + sqrt(d))/2. Compare fifth powers
            # in the quadratic ring, using integer arithmetic throughout.
            t = a[0][0] + a[1][1]
            d = (a[0][0] - a[1][1])**2 + 4 * a[0][1] * a[1][0]
            p, r = 1, 0
            for _ in range(5):
                p, r = t * p + d * r, p + t * r
            margin = 32 * n * s**2 * h - p
            if margin < 0 or margin**2 < d * r**2:
                raise ValueError("operator bound")
    return h, defect


def main():
    totals = [0, 0, 0]
    for bits in product((0, 1), repeat=12):
        slices = tuple((bits[i:i+2], bits[i+2:i+4]) for i in range(0, 12, 4))
        h, defect = check(slices)
        totals[0] += 1
        totals[1] += defect == 0
        totals[2] += h > 0 and defect == 0
    print("2 by 2 by 3 templates, commuting with mean transpose, nonzero such", *totals)

    # The three transpositions sum to J but are not pairwise commuting.
    slices = [tuple(tuple(int(j == p[i]) for j in range(3)) for i in range(3))
              for p in permutations(range(3)) if sum(i == x for i, x in enumerate(p)) == 1]
    if check(slices)[1] or multiply(*slices[:2]) == multiply(*reversed(slices[:2])):
        raise ValueError("noncommuting example")

    # The cyclic differences 0,1 modulo 5 give a rainbow selection with 10 edges.
    defects = []
    for p in permutations(range(5)):
        slices = [tuple(tuple(int(z < 2 and (p[j] - i) % 5 == z) for j in range(5))
                        for i in range(5)) for z in range(5)]
        h, defect = check(slices)
        if h != 10:
            raise ValueError("rainbow diagonal count")
        defects.append(defect)
    print("5 by 5 cyclic example, identifications, min and max defect",
          len(defects), min(defects), max(defects))


if __name__ == "__main__":
    main()
