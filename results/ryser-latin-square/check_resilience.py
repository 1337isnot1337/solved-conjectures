"""Exact checks on the two switches and the subdivided K_3,3 construction."""

from collections import Counter
from itertools import combinations, product


def require(condition):
    if not condition:
        raise ArithmeticError("configuration failed")


def check_flow(moduli):
    group = list(product(*(range(m) for m in moduli)))
    zero = group[0]
    n = len(group)

    def add(*args):
        return tuple(sum(t) % m for t, m in zip(zip(*args), moduli))

    def minus(x):
        return tuple(-a % m for a, m in zip(x, moduli))

    cells = list(product(range(3), repeat=2))
    parts = [[(i + j) % 3 for i, j in cells],
             [(i + j + 1) % 3 for i, j in cells],
             [(i + j + 2) % 3 for i, j in cells]]
    for k in range(3):
        require(all(sorted(row[3*k:3*k+3]) == [0, 1, 2] for row in parts))
        require(all(sorted(row[k::3]) == [0, 1, 2] for row in parts))
    require(all(sorted(p) == [0, 1, 2] for p in zip(*parts)))
    require(all(parts[0].count(k) + parts[1].count(k) == 6 for k in range(3)))

    # Any fixed column totals give a translate of the zero-total array space.
    # Include both the zero and a nonzero example.
    for d in [[zero] * 9, [group[i % n] for i in range(8)]]:
        if len(d) == 8:
            d.append(minus(add(*d)))
        totals = [add(*d[j::3]) for j in range(3)]
        counts = {(i, j): Counter() for i, j in combinations(range(9), 2)}
        for x, y, z, w in product(group, repeat=4):
            a = [x, y, minus(add(x, y)), z, w, minus(add(z, w))]
            a.extend(add(totals[j], minus(a[j]), minus(a[j+3])) for j in range(3))
            b = [add(v, minus(u)) for u, v in zip(a, d)]
            for k in range(3):
                require(add(*a[3*k:3*k+3]) == add(*b[k::3]) == zero)
            require(all(add(minus(u), minus(v), h) == zero for u, v, h in zip(a, b, d)))
            for (i, j), count in counts.items():
                count[a[i], a[j]] += 1
        require(all(len(c) == n*n and set(c.values()) == {n*n} for c in counts.values()))
    print(f"moduli {moduli}: {2*n**4} arrays, 36 joint distributions per example")


def check_switch(n):
    good = 0
    for p, q, b in product(range(1, n), range(1, n), range(n)):
        if p in (q, (-q) % n):
            continue
        rows = [b, (b+p+q) % n]
        cols = [(-p-b) % n, (-q-b) % n]
        require(len(set(rows)) == len(set(cols)) == 2)
        for x, order in [(p, cols), (q, cols[::-1])]:
            require([(-r-c) % n for r, c in zip(rows, order)] == [x, (-x) % n])
        good += 1
    print(f"cyclic {n}: {good} oriented switches")


def check_path():
    for d in range(1, 101):
        for chosen in range(d):
            covered = [i if i < chosen else i+1 for i in range(d-1)]
            require(sorted(covered + [chosen]) == list(range(d)))
    print("5050 choices on paths of up to 100 pairs")


if __name__ == "__main__":
    for moduli in [(3,), (5,), (3, 3)]:
        check_flow(moduli)
    for n in [5, 9, 15]:
        check_switch(n)
    check_path()
