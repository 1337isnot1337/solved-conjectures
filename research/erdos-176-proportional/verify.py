"""Exact arithmetic spot checks for the continuous-rotation proof. Python 3.12+."""

from fractions import Fraction as F
from itertools import combinations, product
from math import factorial, floor, prod


def require(value):
    if not value:
        raise ArithmeticError("failed consistency check")


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def rank(rows):
    basis = {}
    for row in rows:
        v = list(map(F, row))
        for j, reduced in basis.items():
            v = [a - v[j] * b for a, b in zip(v, reduced, strict=True)]
        if any(v):
            j = next(j for j, a in enumerate(v) if a)
            basis[j] = [a / v[j] for a in v]
    return len(basis)


def refined(x, bins):
    if x == 0 or x == F(1, 2):
        return (x,)
    t, level = min(x, 1 - x), 0
    while t < 1:
        t *= 2
        level += 1
    return x > F(1, 2), level, floor((t - 1) * bins)


def paired_path(h, extra):
    # Synthetic translated paths with an exact reflected pair in every class.
    k = 2 * h
    bins = k**6
    scale = factorial(max(i for i in range(1, k + 1) if i**3 <= k))
    z = [F(1, h), F(1, h)] + [F(j, h) for j in range(2, 2 + extra)]
    t = F(1, 10**32)
    w = [(t - t*t) / (h * (1 + t*t)), (-t - t*t) / (h * (1 + t*t))]
    w += [F(0)] * extra
    start = [F(1, 7*h) - (F(h, 2) - F(1, 7)) * b for b in w]
    v = [a + b for a, b in zip(z, w, strict=True)]
    shifts = [(-int(h*a) * pow(h, -1, scale)) % scale for a in z]
    precision = 10**80
    labels, points, offsets, keys = [], [], [], []
    for i in range(k):
        lift = [a + i*b for a, b in zip(start, v, strict=True)]
        y = [a % 1 for a in lift]
        points.append(y)
        offsets.append([i*a - floor(b) for a, b in zip(z, lift, strict=True)])
        labels.append(tuple((floor(bins * ((a + i*s) % scale)), refined(b, bins))
                            for a, b, s in zip(lift, y, shifts, strict=True)))
        keys.append((labels[-1], floor(precision * dot(y, y))))
    candidates = []
    for i, j in combinations(range(k), 2):
        dist = max(min((a-b) % 1, (b-a) % 1)
                   for a, b in zip(points[i], points[j], strict=True))
        require(precision * dist**2 > 16)
        diff = dot(points[j], points[j]) - dot(points[i], points[i])
        if labels[i] == labels[j] and precision * abs(diff) < 1:
            require(offsets[i] == offsets[j])
            require(diff == (j-i) * (2*dot(start, w) + 2*dot(offsets[i], w)
                                      + (i+j)*dot(w, w)))
            candidates.append((i, j))
    require(candidates == [(i, i+h) for i in range(h)])
    require(keys[:h] == keys[h:] and len(set(keys)) == h)
    return rank([offsets[i] for i, j in candidates])


def moment_check():
    # exp(t) = 3, bias 2/5. Each table is checked over all flip outcomes.
    bias = F(2, 5)
    count = 0
    for outer in product((-1, 1), repeat=3):
        for s in (-1, 1):
            expected = [F(0), F(0)]
            for z in product((-1, 1), repeat=3):
                mass = prod((1 + b*bias)/2 for b in z)
                ratio = [F(3)**(s*a*b)/(F(5, 3) + F(4, 3)*s*a*bias)
                         for a, b in zip(outer, z, strict=True)]
                all_keys = prod(ratio)
                repeated = ratio[0]*ratio[2]
                require(all_keys*repeated == prod(ratio[i] for i in (2, 0, 1, 0, 2)))
                expected[0] += mass*all_keys
                expected[1] += mass*repeated
                count += 1
            require(expected == [1, 1])
    return count


if __name__ == "__main__":
    c, et = F(99, 100), F(100)
    mgf = 1 + (1-c*c)*((et-1/et)/2)**2
    require(et**99 > F(7, 2)**200 * mgf**50)
    ranks = [paired_path(h, extra) for h in (5, 11, 13, 17, 19, 23)
             for extra in (0, 1, 2)]
    require(set(ranks) == {1, 2, 3})
    print("Rate above log(7/2),", len(ranks), "paired paths, ranks",
          sorted(set(ranks)), "and", moment_check(), "weighted outcomes.")
