"""Exact finite consistency checks for the written Erdős 197 argument.

Use Python 3.12 or newer without -O. No empirical test here establishes
the measure-theoretic conclusions.
"""

from itertools import product


def check_packing():
    # Occupation on n equal cells. On each t cell the half preimages
    # belong to the indicated single cells, apart from endpoints.
    count = solutions = 0
    for n in range(1, 17):
        for mask in range(1, 1 << n):
            a = (mask & -mask).bit_length() - 1
            b = mask.bit_length()
            count += 1
            for i in range(n):
                hole = not (mask >> i & 1)
                if (mask >> (i // 2) & 1) != (a <= i and hole):
                    break
                if (mask >> ((i + n) // 2) & 1) != (i < b and hole):
                    break
            else:
                solutions += 1
                assert 3 * a == n and 3 * b == 2 * n
                assert mask == (1 << b) - (1 << a)
    assert solutions == 5
    return count, solutions


def admissible(f):
    n = len(f)
    for x in range(n):
        for y in range(n):
            a, b, c = f[x], f[y], f[(2 * y - x) % n]
            if a < b < c or a > b > c or (a == b) != (b == c):
                return False
    return True


def check_orders():
    count = accepted = 0
    for n in (2, 4, 6, 8):
        for f in product(range(4), repeat=n):
            count += 1
            if not admissible(f):
                continue
            accepted += 1
            if min(f) < max(f):
                a, b = f[::2], f[1::2]
                assert max(a) < min(b) or max(b) < min(a)
    return count, accepted


def possible(path):
    reachable = path[0]
    for labels in path[1:]:
        reachable = [a for a in labels if any(b != a for b in reachable)]
    return bool(reachable)


def check_paths():
    choices = [(v,) for v in range(4)] + list(product(range(2), range(2, 4)))
    count = minimal = 0
    for size in range(2, 6):
        for path in product(choices, repeat=size):
            count += 1
            if possible(path) or not possible(path[1:]) or not possible(path[:-1]):
                continue
            minimal += 1
            assert len(path[0]) == len(path[-1]) == 1
            assert all(len(labels) == 2 for labels in path[1:-1])
            forced = path[0][0]
            for labels in path[1:-1]:
                assert forced in labels
                new, = set(labels) - {forced}
                assert forced // 2 != new // 2
                forced = new
            assert forced == path[-1][0]
    return count, minimal


def check_shifts():
    # c and d are measured in units of 1/(2n). The reflected raw
    # offset c+2t-d ranges over an interval of length 2n.
    def shifts(c, d, n):
        actual = {(c + i - d) // (2 * n)
                  for i in range(2 * n) if (c + i - d) % (2 * n) < n}
        predicted = {h for h in range(-4, 5)
                     if c - d - n < 2 * n * h < c - d + 2 * n}
        assert actual == predicted
        return actual

    count = 0
    for n in range(1, 65):
        for c in range(2 * n):
            r = shifts(c, 0, n)
            b = shifts(c - n, 0, n)
            assert (max(len(r), len(b)) == 1) == (c % n == 0)
            count += 2
        for d in range(1, n):
            assert shifts(-n, d, n) == {-1, 0}
            count += 1
    return count


def check_paired_equalities():
    # For any threshold set B the disjoint input set is largest at
    # the full complement. Check the bound at that extremal choice.
    count = 0
    for n in range(2, 13, 2):
        for alpha in range(n):
            for mask in range(1 << n):
                equal = sum(not (mask >> z & 1)
                            and (mask >> ((2 * z - alpha) % n) & 1)
                            for z in range(n))
                assert 3 * equal <= 2 * n
                count += 1
    return count


def check_ladders():
    # The chosen prefix cannot end with two terms of a row whose
    # reflection is still to come.
    n = 13

    def extend(prefix, remaining):
        if not remaining:
            rank = [prefix.index(v) for v in range(n)]
            for v in range(n):
                for step in range(1, n):
                    for d in range(step, min(v, n - 1 - v) + 1, 2 * step):
                        assert (rank[v] < rank[v - d]) == (rank[v] < rank[v + step])
            return 1
        count = 0
        for y in remaining:
            if all(2 * y - x not in remaining for x in prefix):
                count += extend(prefix + (y,), remaining - {y})
        return count

    total = extend((), set(range(n)))
    assert total > 0
    return total


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    print("packing masks and solutions", *check_packing())
    print("cyclic scores and admissible orders", *check_orders())
    print("paths and minimal obstructions", *check_paths())
    print("shift intervals", check_shifts())
    print("paired equality bounds", check_paired_equalities())
    print("orders on 13 positions", check_ladders())
