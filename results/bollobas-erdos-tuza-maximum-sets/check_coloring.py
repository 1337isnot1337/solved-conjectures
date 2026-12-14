"""Checks of the modified sender rules in coloring.md, using only the standard library."""

from itertools import combinations, product


def allocation():
    # Small synthetic menus with some deliberately unserviceable identifiers.
    # These test the matching argument, not the external disperser theorem.
    tests = 0
    leftover = 0
    ids = range(11)
    for K in range(1, 10):
        half = (K + 1)//2
        menus = [{x % 2} if x < half-1 else set(range(x % 3, x % 3 + 4*K))
                 for x in ids]
        for group in combinations(ids, half):
            assert len(set.union(*(menus[x] for x in group))) >= 4*K
        for size in range(K+1):
            for requests in combinations(ids, size):
                for blocked in (set(), {0}, {0, 1}):
                    # Includes more blocked buckets than the proof needs.
                    used = set(blocked)
                    pending = []
                    for x in requests:
                        free = menus[x] - used
                        if free:
                            used.add(min(free))
                        else:
                            pending.append(x)
                    assert not any(menus[x] - used for x in pending)
                    assert len(pending) <= K//2
                    assert len(used - blocked) + len(pending) == size
                    leftover += bool(pending)
                    tests += 1
    assert leftover
    print(f"Greedy matchings: {tests} cases, {leftover} with deferrals")

    counts = 0
    for H in range(1, 2001):
        K = H
        while K:
            B = (100*H+K-1)//K
            assert 20*((5*H)//B) <= K
            assert B*K <= 101*H
            K //= 2
            counts += 1
    print(f"Blocked-bucket and sender counts: {counts} stages")


def variants():
    # Nonconstant identifier polynomials and two separate sources of marks.
    coords = set(range(1, 6))
    ids = range(1, 49)
    P = {x: {j: (x % 7 + (x//7)*j) % 7 for j in coords} for x in ids}
    collisions = {(x, y): {j for j in coords if P[x][j] == P[y][j]}
                  for x, y in product(ids, repeat=2)}
    assert all(cols == coords if x == y else len(cols) <= 1
               for (x, y), cols in collisions.items())
    cases = 0
    tight = 0
    for y in ids:
        for x, z in combinations(set(ids)-{y}, 2):
            marks = collisions[x, y] | collisions[z, y]
            for a, b in combinations(coords, 2):
                # The target unit y touches the tests numbered a and b.
                free = coords - marks - {a, b}
                assert free
                tight += len(free) == 1
                cases += 1
    assert tight
    print(f"Two mark sources and two test endpoints: {cases} cases, {tight} tight")

    # Directly form edges between tests. A full sender for y forbids every
    # allowed variant of the endpoint, without a same-index mark edge.
    total = 0
    for y in ids:
        source_tests = [(j, P[y][j]) for j in coords]
        for a, i, j in product(coords, repeat=3):
            if a in (i, j):
                continue
            # The endpoint carries the coordinates i,j of two different
            # units, y and z. Either unit can be the intended target.
            z = 1 + (y % 48)
            endpoint = {y: i, z: j}
            marks = {(u, obj) for u, value in source_tests for obj in endpoint
                     if endpoint[obj] == u and P[obj][u] == value}
            assert (i, y) in marks and all(u != a for u, _ in marks)
            reverse = {(u, obj) for u in coords for obj in endpoint
                       if endpoint[obj] == u and P[obj][u] == P[z][u]}
            assert (j, z) in reverse and all(u != a for u, _ in reverse)
            total += 1
    print(f"All {total} variants forbidden at a named test endpoint")


def bit_checks():
    # Exhaust all two-input truth tables. A gate slot can be filled iff
    # the three separate bit slots give a valid word for this gate.
    for table in product((0, 1), repeat=4):
        tuples = [(i, j, table[2*i+j]) for i, j in product((0, 1), repeat=2)]
        for bits in product((0, 1), repeat=3):
            compatible = [t for t in tuples if all(a == b for a, b in zip(t, bits))]
            assert len(compatible) == (bits[2] == table[2*bits[0]+bits[1]])
    print("All 16 binary gate tables passed")


if __name__ == "__main__":
    allocation()
    variants()
    bit_checks()
