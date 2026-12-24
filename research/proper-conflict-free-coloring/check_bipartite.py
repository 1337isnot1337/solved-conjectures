"""Finite checks of the fifth-color argument. Standard Python 3.10+."""
from itertools import combinations


def reduce_rows(rows):
    """Eliminate on columns, recording the original rows summed at each step."""
    pivots, relations = {}, []
    for i, row in enumerate(rows):
        used = 1 << i
        while row:
            key = row.bit_length() - 1
            if key not in pivots:
                pivots[key] = row, used
                break
            previous, indices = pivots[key]
            row ^= previous
            used ^= indices
        if not row:
            relations.append(used)
    return pivots, relations


def odd_sets(rows):
    _, basis = reduce_rows(rows)
    span = [0]
    for v in basis:
        span += [u ^ v for u in span]
    return len(basis), [u for u in span if u.bit_count() % 2]


def solve(rows):
    pivots, relations = reduce_rows(rows)
    assert all(v.bit_count() % 2 == 0 for v in relations)
    answer = 0
    for i, (row, used) in sorted(pivots.items()):
        if ((row & answer).bit_count() + used.bit_count()) % 2:
            answer |= 1 << i
    assert all((answer & row).bit_count() % 2 for row in rows)
    return answer


def choose(rows, targets, opposite, limit):
    """Try centers on this side. Rows are their neighborhoods on the other side."""
    available = [i for i, row in enumerate(rows) if not row & opposite]
    for length in range(limit + 1):
        for group in combinations(available, length):
            covered = 0
            for i in group:
                if covered & rows[i]:
                    break
                covered |= rows[i]
            else:
                if all(u & covered for u in targets):
                    return sum(1 << i for i in group)
    raise AssertionError("No suitable centers")


def check(n, steps):
    sides = [[[(i + sign*s) % n for s in steps] for i in range(n)] for sign in (1, -1)]
    masks = [[sum(1 << j for j in row) for row in side] for side in sides]
    a, b = masks
    assert all(row.bit_count() == 4 for row in a + b)
    k, left = odd_sets(a)
    r, right = odd_sets(b)
    assert k == r
    if k > 2 and any(u.bit_count() <= 10*k - 6 for u in left + right):
        return None
    x = choose(a, right, 0, k)
    y = choose(b, left, x, k)
    colors = []
    for start, centers, rows in [(1, x, b), (3, y, a)]:
        bits = solve([row for row in rows if not row & centers])
        colors.append([5 if centers >> i & 1 else start + (bits >> i & 1)
                       for i in range(n)])
    for side in (0, 1):
        for i, neighbors in enumerate(sides[side]):
            seen = [colors[1-side][v] for v in neighbors]
            assert colors[side][i] not in seen
            assert any(seen.count(c) == 1 for c in seen)
    return k, bool(left), bool(right)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable checks.")
    total = 0
    for n in range(5, 17):
        for rest in combinations(range(1, n), 3):
            result = check(n, (0, *rest))
            total += result is not None
    print("Tested step sets including zero, orders per side 5 through 16:", total)
    for n in range(5, 35):
        if n % 4:
            assert check(n, (0, 1, 2, 3)) == (1 if n % 2 else 2, True, True)
    assert check(81, (0, 1, 3, 4)) == (3, True, True)
    print("Both systems inconsistent in the consecutive-step tests and at nullity three.")
