"""Two exchanges that work for any of the simultaneous switches.

Run python3 -IB cycle_moves.py in this directory.
"""
from itertools import combinations, product
from pathlib import Path
from runpy import run_path


if not __debug__:
    raise RuntimeError("Assertions must be enabled")

old = run_path(str(Path(__file__).resolve().with_name("switched_columns.py")))
normal, success = old["normal"], old["tests"]["success"]
T, V = range(3), range(34)
START = [ord(x)-ord("a") for x in "bfgehgeaikcbjcaiijkjhebdafckhdgfdl"]
S, U = (7, 0), (26, 29)


def exchange(p, x, y):
    q = p.copy()
    q[x], q[y] = q[y], q[x]
    return q


def pool():
    """Take all choices on each of the five sectors of each group."""
    result = set()
    owners = set()

    def add(indices, offsets):
        moves = [normal(j, offsets[j], (-2*offsets[j]) % 11) for j in indices]
        for m in moves:
            assert m[33] not in owners
            owners.add(m[33])
        sides = [{11*j+(offsets[j]+z) % 11 for j in T for z in (d, -d)}
                 for d in range(1, 6)]
        for side in sides:
            for x in side:
                assert len({m[x] for m in moves}) == len(moves)
                assert all(m[x] in side for m in moves)
        for m in moves:
            for choice in product(moves, repeat=5):
                a = list(m)
                for side, selected in zip(sides, choice):
                    for x in side:
                        a[x] = selected[x]
                assert all(a[x] != x and a[a[x]] == x for x in V)
                result.add(tuple(a))

    for j, a in product(T, (1, 3, 4, 5, 9)):
        origins = [0]*3
        origins[j], origins[(j+1) % 3], origins[(j+2) % 3] = a, 8*a % 11, 6*a % 11
        add((j, (j+1) % 3), origins)
    add(T, (0, 0, 0))
    assert owners == set(range(33))
    assert len(result) == 30*32 + 3*243 == 1689
    return result


def tight_example():
    # Exchange steps 1 and 2 in every pair and rotate both at zero.
    out = list(old["example"]())
    for j, a in product(T, (1, 3, 4, 5, 9, 0)):
        b, c = 8*a % 11, 6*a % 11
        m, n = old["switched"](j, a, b, c, 2)
        side = {11*((j+h) % 3)+(x+t) % 11
                for h, x in enumerate((a, b, c)) for t in (2, -2)}
        for x in side:
            out[m[33]][x] = m[x]
            if a:
                out[n[33]][x] = n[x]
    old["tests"]["proper"](out)
    return out


def obstruction(palette):
    # A ten-set consisting of five edges of colour zero must contain
    # exactly two edges of some other colour.
    edges = [[(x, y) for x, y in enumerate(m) if x < y] for m in palette]
    checked = 0
    for five in combinations(edges[0], 5):
        points = {z for e in five for z in e}
        assert any(sum(x in points and y in points for x, y in E) == 2
                   for E in edges[1:])
        checked += 1
    assert checked == 6188
    print(checked, "ten-sets exclude an individual one-switch description")


def check():
    assert sorted(START) == [i//3 for i in V]
    assert len({START[i] for i in S + U}) == 4
    left, right = exchange(START, *S), exchange(START, *U)
    final = exchange(left, *U)
    assert final == exchange(right, *S)
    family = pool()
    palette = tight_example()
    obstruction(palette)
    assert set(map(tuple, palette)) <= family
    for position, fixed in [(START, {0, 10, 11, 14, 22, 24, 26}),
                            (left, {10, 26}), (right, {0, 11, 14, 22, 24})]:
        possible = {m[33] for m in family if success(position, m)}
        assert set(range(33)) - possible == fixed
    assert all(success(final, m) for m in family)
    for x, y in combinations(range(33), 2):
        if START[x] != START[y]:
            # Every completion uses one matching with each prescribed root mate.
            p = exchange(START, x, y)
            assert len({m[33] for m in family if success(p, m)}) < 33
    print(len(family), "maps, 495 unsuccessful exchanges, both orders win")
    print("Factorizations up to colour names", 2**75 * 6**5)
    failures = [[m[33] for m in palette if not success(p, m)]
                for p in (START, left, right, final)]
    assert failures == [[0, 10, 11, 14, 22, 24, 26], [10, 26], [0, 11, 14, 22, 24], []]
    print("Example failures", failures)


if __name__ == "__main__":
    check()
