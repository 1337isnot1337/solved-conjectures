"""Check bond risks against an independent enumeration of bounded integer flows."""

from fractions import Fraction
from itertools import product
from math import comb


def tail(z, upper):
    return sum(comb(z, i) for i in range(min(z, upper) + 1))


def check_count_bound():
    low = Fraction(18392867552, 10**10)
    high = Fraction(18392867553, 10**10)
    def polynomial(x):
        return x**3 - x**2 - x - 1
    assert polynomial(low) < 0 < polynomial(high)
    assert Fraction(9, 8)**5 < low
    count = 0
    for d in range(1, 81):
        ell = (d - 1) // 5
        bound = 2 * high**(4 * ell - d)
        for z in range(d + 1):
            for a in range(d - z + 1):
                b = d - z - a
                if max(a, b) > 3 * min(a, b):
                    continue
                count += 1
                bad = tail(z, ell - a) + tail(z, ell - b)
                assert Fraction(bad, 2**z) <= bound
                if bad:
                    assert 5 * z > d and z >= d - 4 * ell
    return count


def integer_rows(n, edges, capacity):
    adjacency = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        adjacency[u].append((v, i))
        adjacency[v].append((u, i))
    seen = {0}
    order = [0]
    tree = []
    for u in order:
        for v, i in adjacency[u]:
            if v not in seen:
                seen.add(v)
                order.append(v)
                tree.append((v, u, i))
    assert len(seen) == n
    free = sorted(set(range(len(edges))) - {i for _, _, i in tree})
    for values in product(range(-capacity, capacity + 1), repeat=len(free)):
        flux = [0] * len(edges)
        divergence = [0] * n
        for i, value in zip(free, values):
            u, v = edges[i]
            flux[i] = value
            divergence[u] += value
            divergence[v] -= value
        for v, u, i in reversed(tree):
            if abs(divergence[v]) > capacity:
                break
            flux[i] = divergence[v] if edges[i][1] == v else -divergence[v]
            divergence[u] += divergence[v]
        else:
            assert divergence[0] == 0
            yield tuple(flux)


def connected(shore, edges):
    if not shore:
        return False
    seen = {min(shore)}
    while True:
        new = set(seen)
        for u, v in edges:
            if u in seen and v in shore:
                new.add(v)
            if v in seen and u in shore:
                new.add(u)
        if new == seen:
            return new == shore
        seen = new


def physical_test(n, edges):
    vertices = set(range(n))
    bonds = []
    for mask in range(1, 1 << n, 2):
        shore = {i for i in vertices if mask >> i & 1}
        if connected(shore, edges) and connected(vertices - shore, edges):
            plus = sum(1 << i for i, (u, v) in enumerate(edges) if u in shore and v not in shore)
            minus = sum(1 << i for i, (u, v) in enumerate(edges) if v in shore and u not in shore)
            bonds.append((plus, minus))
    five = {sum(1 << i for i, a in enumerate(row) if a > 0)
            for row in integer_rows(n, edges, 4) if all(row)}
    starts = set()
    for row in integer_rows(n, edges, 3):
        zero = tuple(i for i, value in enumerate(row) if not value)
        if zero and len({v for i in zero for v in edges[i]}) == 2 * len(zero):
            starts.add((sum(1 << i for i, a in enumerate(row) if a > 0), zero))
    failed = completions = 0
    for fixed, zero in starts:
        directions = [fixed | sum(1 << i for i, sign in zip(zero, signs) if sign)
                      for signs in product((0, 1), repeat=len(zero))]
        excluded = set()
        zero_mask = sum(1 << i for i in zero)
        for plus, minus in bonds:
            cut = plus | minus
            d = cut.bit_count()
            z = (cut & zero_mask).bit_count()
            ell = (d - 1) // 5
            a = ((plus & fixed) | (minus & ~fixed & ~zero_mask)).bit_count()
            b = d - z - a
            count = 0
            for orientation in directions:
                out = ((plus & orientation) | (minus & ~orientation)).bit_count()
                if min(out, d - out) <= ell:
                    excluded.add(orientation)
                    count += 1
            assert count == (tail(z, ell - a) + tail(z, ell - b)) * 2**(len(zero) - z)
        assert excluded == set(directions) - five
        completions += len(directions)
        failed += len(excluded)
    return len(starts), completions, failed


if __name__ == "__main__":
    cube = [(u, u ^ bit) for u in range(8) for bit in [1, 2, 4] if u < (u ^ bit)]
    starts, completions, failed = physical_test(8, cube)
    assert failed and failed < completions
    print(f"{check_count_bound()} feasible cut-count triples through width 80")
    print(f"{starts} cube starting orientations, {completions} completions, "
          f"{failed} excluded by both bonds and integer flow enumeration")
