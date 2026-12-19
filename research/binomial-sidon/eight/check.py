"""Finite checks for the supplementary integer labels. Standard library only."""

from collections import Counter
from itertools import permutations, product


def require(condition):
    if not condition:
        raise ValueError("check failed")


def residue(point):
    if len(point) == 1:
        return point[0] ** 3 % 5
    if len(point) == 2:
        x, y = point
        return (x**3 + x*y**2 + y**3 + x) % 5
    x, y, z = point
    # Columns of multiplication by x + yu + zu², where u³ = -u - 1.
    (a, b, c), (d, e, f), (g, h, i) = (
        (x, -z, -y), (y, x-z, -y-z), (z, y, x-z)
    )
    det = a*(e*i-h*f) - b*(d*i-g*f) + c*(d*h-g*e)
    require(det == x**3-2*x**2*z+x*y**2+3*x*y*z+x*z**2-y**3-y*z**2+z**3)
    require(bool(det % 5) == any(point))
    return (det + z**2 + y + 2*z + 1) % 5


def shift(c, t, v):
    return tuple((a+t*b) % 5 for a, b in zip(c, v))


def check_labels(dimension, expected, length):
    points = list(product(range(5), repeat=dimension))
    counts = Counter()
    label = {}
    for x in points:
        r = residue(x)
        label[x] = r + 5*counts[r]
        counts[r] += 1
    require([counts[r] for r in range(5)] == expected)
    require(len(set(label.values())) == len(points))
    require(min(label.values()) == 0 and max(label.values())+1 == length)
    forbidden = {5*(a-b) for a, b in product(label.values(), repeat=2)}
    for c, v in product(points, repeat=2):
        if any(v):
            a, b, e, f = [label[shift(c, t, v)] for t in (2, -2, 1, -1)]
            delta = a-b+3*(e-f)
            require(delta % 5 and delta not in forbidden)
    print(dimension, "fibers", expected, "length", length,
          "directed differences", len(points)*(len(points)-1))
    if dimension <= 2:
        # Direct enumeration using the field, with u² = 2 for dimension two.
        def square(x):
            if dimension == 1:
                return (x[0]**2 % 5,)
            a, b = x
            return ((a*a+2*b*b) % 5, 2*a*b % 5)

        outputs = {(shift(x, 3, y), shift(square(x), 3, square(y)),
                    label[x]+3*label[y]+5*label[z])
                   for x, y, z in product(points, repeat=3)}
        require(len(outputs) == len(points)**3)
        print("distinct triple outputs", len(outputs))


def check_digit_table():
    rows = {
        "234": {5, 10},
        "243": {1, 2, 4, 6, 7, 8, 12, 13},
        "324": {2, 4, 6, 7, 8, 9, 11},
        "342": {2, 3, 4, 11, 14},
    }
    rows["432"] = rows["243"]
    rows["423"] = rows["324"]
    tally = Counter()
    for s in permutations(range(5)):
        start = s.index(0)
        step = s.index(1)-start
        row = "".join(str(s[(start+j*step) % 5]) for j in (2, 3, 4))
        tally[row] += 1
        differences = {
            s[(c+2*v) % 5]-s[(c-2*v) % 5]+3*(s[(c+v) % 5]-s[(c-v) % 5])
            for c in range(5) for v in range(1, 5)
        }
        require({a for a in differences if a > 0} == rows[row])
        require(differences == {-a for a in differences})
        possible = {a+5*(b-c) for a in differences | {0} for b in s for c in s}
        if row == "234":
            require(5 in differences)
        else:
            require(all(a % 5 for a in differences))
            require(set(range(-24, 25)) <= possible)
            require({a for a in possible if a % 25 == 0} == {0})
    require(tally == {row: 20 for row in rows})
    print(sum(tally.values()), "digit permutations,", len(tally), "rows")


if __name__ == "__main__":
    require(all((t**3+t+1) % 5 for t in range(5)))
    check_labels(1, [1]*5, 5)
    check_labels(2, [5]*5, 25)
    check_labels(3, [26]*4+[21], 129)
    check_digit_table()
