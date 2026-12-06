"""Check the crossing inequality on two 262-site hosts and the full pin theorem.

Run python3 verify_ternary_crossing_orientation.py. The two fixture constructors
supply the ordinary arcs and matching edges; their connectivity tests are separate.
"""

from collections import Counter
from itertools import combinations, product

from verify_ternary_pivot_fixture import fixture
from verify_ternary_triple_restoration import divergence, integral_test, tree_cut_basis


def three_shores(n, ordinary, holes):
    """Every three-edge cut crosses at most three edges of the chosen tree."""
    full = (1 << n) - 1
    basis = tree_cut_basis(n, ordinary)
    shores = {}
    for k in (1, 2, 3):
        for terms in combinations(basis, k):
            boundary = 0
            for _, wires in terms:
                boundary ^= wires
            if boundary.bit_count() != 3:
                continue
            shore = 0
            for sites, _ in terms:
                shore ^= sites
            outgoing = 0
            while boundary:
                bit = boundary & -boundary
                boundary ^= bit
                tail, _ = ordinary[bit.bit_length() - 1]
                outgoing += shore >> tail & 1
            if outgoing not in (0, 3):
                continue
            if outgoing == 0:
                shore ^= full
            row = {}
            for i, (u, v) in enumerate(holes):
                direction = (shore >> u & 1) - (shore >> v & 1)
                if direction:
                    row[i] = direction
            assert shore not in shores
            shores[shore] = row
    return shores


def crossing_test(n, holes, shores, separated):
    full = (1 << n) - 1
    histogram = Counter(len(row) for row in shores.values())
    assert histogram == {0: 252, 1: 20, 2: 6, 3: 2}
    crossings = active = 0
    violations = []
    for s, t in combinations(shores, 2):
        meet, join = s & t, s | t
        p, q = s & ~t, t & ~s
        if not (meet and join != full and p and q):
            continue
        assert meet in shores and join in shores
        crossings += 1
        demand = int(len(shores[s]) == 3) + int(len(shores[t]) == 3)
        active += demand > 0
        diagonal = sum(bool((p >> u & 1) and (q >> v & 1) or
                            (q >> u & 1) and (p >> v & 1)) for u, v in holes)
        rhs = int(len(shores[meet]) == 3) + int(len(shores[join]) == 3) + diagonal
        if demand > rhs:
            violations.append((demand, len(shores[meet]), len(shores[join]), diagonal))
            # In this fixture the two extreme banks and the smaller difference
            # are precisely the two three-vertex trees and their common pivot.
            assert (meet.bit_count(), (full ^ join).bit_count(),
                    min(p.bit_count(), q.bit_count())) == (3, 3, 1)
    assert (crossings, active) == ((46, 6) if separated else (55, 11))
    assert violations == ([] if separated else [(2, 2, 2, 1)])
    return crossings, active, len(violations)


def propagate(partial, clauses):
    row = list(partial)
    while True:
        changed = False
        for clause in clauses:
            if any(row[i] == -out for i, out in clause.items()):
                continue
            free = [i for i in clause if not row[i]]
            if not free:
                return None
            if len(free) == 1:
                i = free[0]
                row[i] = -clause[i]
                changed = True
        if not changed:
            return tuple(row)


def midpoint_ok(row, clauses):
    # Twice the expected number of incoming marks under fair free signs.
    return all(sum(1 - row[i] * out for i, out in clause.items()) >= 2 for clause in clauses)


def pin_test(n, ordinary, holes, shores):
    clauses = [row for row in shores.values() if len(row) == 3]
    unit = divergence(n, ordinary, [1] * len(ordinary))
    assert all(d % 3 == 0 for d in unit)
    target = [5 * (d // 3) for d in unit]
    exact = [row for row in product((-1, 1), repeat=len(holes))
             if integral_test(n, ordinary, holes, row, target, unit)]
    assert len(exact) == 24
    partials = extendible = forced = one_pin = 0
    for partial in product((-1, 0, 1), repeat=len(holes)):
        partials += 1
        completions = [row for row in exact if all(p in (0, x) for p, x in zip(partial, row))]
        result = propagate(partial, clauses)
        assert bool(completions) == (result is not None)
        if sum(x != 0 for x in partial) == 1:
            assert midpoint_ok(partial, clauses) and completions
            one_pin += 1
        if result is not None:
            extendible += 1
            forced += partial != result
            assert midpoint_ok(result, clauses)
            assert all(all(p in (0, x) for p, x in zip(result, row)) for row in completions)
    assert (partials, extendible, forced, one_pin) == (243, 224, 52, 10)
    return partials, extendible, forced, one_pin


def strand_distance():
    # Distribute two original marked vertices along each three-arm half-star.
    # s and t are core vertices; r is the additional mark on their central strand.
    arms = [x for x in product(range(3), repeat=3) if sum(x) == 2]
    largest = 0
    for (sc, sa, sb), (tc, ta, tb) in product(arms, repeat=2):
        length = sc + tc + 2
        if length > 4:
            continue
        # Attach a feeder from t. A newly included marked vertex is at depth
        # at most three; depth four would already be the next cubic core site.
        for old_depth, other_depth in ((ta, tb), (tb, ta)):
            for new in range(old_depth + 1, 4):
                distances = [new + length - z for z in range(1, length)]
                distances += [new + length + z for count in (sa, sb) for z in range(1, count + 1)]
                distances += [new + z for z in range(1, other_depth + 1)]
                distances += [new - z for z in range(1, old_depth + 1)]
                assert len(distances) == 5
                largest = max(largest, max(distances))
    assert largest == 9
    return largest


def main():
    for separated in (True, False):
        n, ordinary, holes = fixture(separated)
        shores = three_shores(n, ordinary, holes)
        total, active, failures = crossing_test(n, holes, shores, separated)
        name = "Separated" if separated else "Pinched"
        print(f"{name}: {len(shores)} shores, {total} crossing pairs, "
              f"{active} active crossings, crossing-law violations = {failures}")
        if separated:
            partials, accepted, forced, single = pin_test(n, ordinary, holes, shores)
            print(f"{accepted}/{partials} partial assignments extend, {forced} need propagation; "
                  f"all {single} single-pin midpoints feasible")
    print(f"Greatest tree distance from any of the five old marks to an added mark: {strand_distance()}")


if __name__ == "__main__":
    main()
