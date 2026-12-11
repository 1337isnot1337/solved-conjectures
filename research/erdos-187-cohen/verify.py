"""Exact checks for the grid, box and crossing arguments in Cohen's problem.

Finite parameters exercise the local inequalities, independently of the
asymptotic parameter choices or existence of the random assignments.
All distances and lifted coordinates below are scaled by P.
"""

from collections import Counter, defaultdict
from itertools import product
from math import lcm


def require(condition, witness):
    if not condition:
        raise ArithmeticError(witness)


B, R, q, D, U, length = 16, 2**24, 8192, 2, 256, 40
A = B * R
P = A * q**D
DELTAS = tuple(q**j for j in reversed(range(D)))
M = lcm(*range(1, 7))


def centered(n):
    return (n + P//2) % P - P//2


def word(start, step):
    values = [start + i*step for i in range(length)]
    snapped = [n//B*B for n in values]
    y = [tuple(centered(n*r) for r in DELTAS) for n in snapped]
    w = [tuple(coord + n % B * r for coord, r in zip(row, DELTAS))
         for row, n in zip(y, values)]
    boxes = [tuple((x + P//2)*U//P for x in row) for row in y]
    bands = [q*q*sum(x*x for x in row)//P**2 for row in y]
    return snapped, y, w, boxes, bands


def fine_cell(x):
    distance = P//2 - abs(x)
    if distance in (0, P//2):
        return (x,)
    unit = 1 << (distance.bit_length() - 1)
    return (x < 0, unit, U*(distance-unit)//unit)


def runs(a):
    return Counter(x for i, x in enumerate(a) if i == 0 or x != a[i-1])


def inspect(start, step, stats):
    snapped, y, w, boxes, bands = word(start, step)
    witness = (start, step)
    stats["words"] += 1
    visits = defaultdict(list)
    for t, box in enumerate(boxes):
        visits[box].append(t)
    for indices in visits.values():
        tags = [bands[t] for t in indices]
        require(max(runs(tags).values()) <= 20, witness)
        if len(indices) < 2:
            continue
        s, t = indices[:2]
        for u in indices[2:]:
            for r in range(D):
                require((t-s)*(w[u][r]-w[s][r]) == (u-s)*(w[t][r]-w[s][r]), witness)
        close = any(3*q*max(abs(x-z) for x, z in zip(w[s], w[t])) < P
                    for s, t in zip(indices, indices[1:]))
        if close:
            stats["close boxes"] += 1
            require(max(runs(tags).values()) <= 2, witness)
            for u in indices:
                offset = (w[u][-1] - w[s][-1] + (start+s*step) % B)//B
                require(y[u] == tuple(x + B*offset*r for x, r in zip(y[s], DELTAS)), witness)
        else:
            stats["separated boxes"] += 1
            require(max(Counter(tags).values()) <= 20, witness)
    if U*abs(centered(step)) <= 2*P:
        # Direct count per key also bounds the runs of any union of keys.
        require(max(runs(list(zip(boxes, bands))).values()) <= 20, witness)
        stats["slow words"] += 1
    if A <= step and 2*(length-1)*step < P:
        require(max(Counter(zip(boxes, bands)).values()) <= 20, witness)
        stats["target words"] += 1

    labels = [(tuple(fine_cell(x) for x in row),
               tuple(n*r*U//P % (M*U) for r in DELTAS)) for n, row in zip(snapped, y)]
    if not any(labels[t] == labels[t+h] for h in range(1, 7) for t in range(length-h)):
        return
    stats["short returns"] += 1
    for j, r in enumerate(DELTAS):
        v = centered(step*r)
        require(U*abs(v) <= 2*P, witness)
        lifts = [start*r + t*v - ((start+t*step) % B)*r for t in range(length)]
        shifts = {(x+P//2)//P for x in lifts}
        if len(shifts) == 1:
            continue
        stats["cut crossings"] += 1
        require(abs(v) <= 2*B*r, witness)
        cut = min(shifts)*P + P//2
        encoded = [(start*r - cut + t*v)//(B*r) for t in range(length)]
        require(all(abs(z) <= 2*length+2 for z in encoded), witness)
        require([centered(P//2+z*B*r) for z in encoded] == [row[j] for row in y], witness)


def main():
    stats = Counter()
    # Include both sides of each cut, the period seam and rounding ties.
    bases = [0, P//2, A*q//2, P//2 + A*q//2, P//3]
    starts = {x + y for x in bases for y in (-2*B-1, -B, -1, 0, 1, B-1, B, A//3)}
    shifts = [0, 1, B-1, B, B+1, A//4, A, A*q, A*q//U]
    steps = {abs(x + sign*y) for x, sign, y in product(
        [0, P, P//2, P//3, P//5, A*q//3, M*P], (-1, 1), shifts)}
    for a, d in product(sorted(starts), sorted(steps - {0})):
        inspect(a, d, stats)
    require(len(stats) == 7 and min(stats.values()) > 0, stats)
    print(dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
