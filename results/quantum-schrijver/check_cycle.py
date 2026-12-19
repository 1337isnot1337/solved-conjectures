"""Check all principal minors of the cyclic construction in exact arithmetic."""

from fractions import Fraction as Q
from math import prod


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def determinant(a):
    # Independent signed permutation expansion with sparse rows.
    if not a:
        return 1
    return sum((-1)**j * x * determinant([r[:j] + r[j+1:] for r in a[1:]])
               for j, x in enumerate(a[0]) if x)


def reachable(a):
    seen, pending = {0}, [0]
    while pending:
        j = pending.pop()
        for i, row in enumerate(a):
            if row[j] and i not in seen:
                seen.add(i)
                pending.append(i)
    return len(seen) == len(a)


def verify(n, varied):
    # Store each column times the square root of its denominator. This
    # makes every minor an integer times a known inverse square root.
    m = n//2
    groups = [list(range(i, min(n, i+2))) for i in range(0, n, 2)]
    a = [[0]*n for _ in range(n)]
    inner, outer, d = [], [], []
    for i, group in enumerate(groups):
        nxt = groups[(i+1) % len(groups)]
        x = (i % 3 + 1 if varied else 1) if len(group) == 2 else 0
        y = (i % 4 + 1) if varied else 2
        inner.append(x)
        outer.append(y)
        d.extend([x*x+len(nxt)*y*y]*len(group))
        if x:
            p, q = group
            a[p][q], a[q][p] = x, -x
        for j in group:
            for k in nxt:
                a[k][j] = y

    check(m >= 1 and len(groups) >= 2, "groups")
    check(reachable(a) and reachable(list(zip(*a))), "strong connectivity")
    for j in range(n):
        column = [row[j] for row in a]
        check(a[j][j] == 0 and sum(bool(x) for x in column) <= 3, "sparsity")
        check(sum(x*x for x in column) == d[j], "unit column")
    mass = Q(0)
    nonzero = 0
    for mask in range(1 << n):
        ids = [i for i in range(n) if mask >> i & 1]
        actual = determinant([[a[i][j] for j in ids] for i in ids])
        sizes = [sum((mask >> j) & 1 for j in group) for group in groups]
        expected = 0
        if 1 not in sizes:
            expected = prod(x*x for x, k in zip(inner, sizes) if k == 2)
        if all(k == 1 for k in sizes):
            expected = (-1)**(len(groups)-1) * prod(outer)
        check(actual == expected, (n, mask, actual, expected))
        if actual:
            mass += Q(actual**2, prod(d[j] for j in ids))
            nonzero += 1
    t = [Q(inner[j]**2, d[2*j]) for j in range(m)]
    check(nonzero == 2**(m+1), "support size")
    check(mass == prod(1+x*x for x in t) + prod(1-x for x in t), "total")
    return 1 << n


def main():
    count = sum(verify(n, varied) for n in range(3, 13) for varied in (False, True))
    print(count, "signed minors and 20 normalized sums passed in orders 3 to 12")


if __name__ == "__main__":
    main()
