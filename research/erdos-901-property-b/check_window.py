"""Small exact checks of the two-cap formula and the projected test bound."""

from fractions import Fraction as Q
from itertools import combinations


def subsets(full):
    mask = full
    while True:
        yield mask
        if not mask:
            break
        mask = (mask - 1) & full


def points(mask):
    while mask:
        x = mask & -mask
        yield x
        mask ^= x


def systems():
    yield 5, 3, [sum(1 << x for x in e) for e in combinations(range(5), 3)]
    yield 7, 3, [sum(1 << ((i + j) % 7) for j in (0, 1, 3)) for i in range(7)]
    yield 7, 4, [sum(1 << x for x in e) for e in combinations(range(7), 4)
                 if sum(e) % 3 == 1]


def cap(v, n, edges):
    full = (1 << v) - 1
    assert len(set(subsets(full))) == 2**v
    formulas = nested = localized = 0
    for size in (n, 3 * n, 11 * n):
        def phi(u):
            return Q(u * u, size + u)

        total = {}
        values = {}
        for mask in subsets(full):
            rows = [e for e in edges if e & ~mask == 0]
            u = len(rows)
            values[mask] = phi(u)
            m = {x: sum(bool(e & x) for e in rows) for x in points(full)}
            gamma = {x: Q(size * d * (u - d), (size + u) * (size + u - d))
                     for x, d in m.items()}
            total[mask] = sum(gamma.values())
            assert total[mask] == sum(phi(u) - phi(u - d) for d in m.values()) - n * phi(u)
            formulas += 1
            for test in edges:
                d = [m[x] for x in points(test)]
                hit = sum(d)
                local = sum(gamma[x] for x in points(test))
                if u and u >= Q(n, 5) and u - max(d) >= Q(n, 6) and size == n:
                    assert local >= Q(n * hit, 42 * u)
                    localized += 1
                if u - max(d) >= size and 2 * hit >= u:
                    assert local >= Q(size, 8)
                    localized += 1
        for bigger in subsets(full):
            for smaller in subsets(bigger):
                assert total[smaller] <= 2 * total[bigger]
                nested += 1
        for y in (Q(1, 3), Q(1, 2), Q(2, 3)):
            def mass(mask):
                k = mask.bit_count()
                return y**k * (1 - y)**(v - k)

            expected = sum(mass(a) * values[a] for a in subsets(full))
            derivative = sum(mass(a) * values[a] *
                             (a.bit_count() / y - (v - a.bit_count()) / (1 - y))
                             for a in subsets(full))
            assert y * derivative - n * expected == sum(
                mass(a) * total[a] for a in subsets(full))
    assert (formulas, nested) == (3 * 2**v, 3 * 3**v)
    return formulas, nested, localized


def projected(v, n, edges):
    """A contact on a fresh test point persists on projection, for all orders of deletion."""
    full = (1 << v) - 1
    checks = 0
    for test in edges:
        for fresh in subsets(test):
            if not fresh:
                continue
            for mask in subsets(full):
                def covered(row):
                    return {e & row for e in edges
                            if (e & row).bit_count() == 1 and not e & ~row & ~mask}

                old = {x for x in covered(test) if x & fresh}
                assert old <= covered(fresh)
                checks += 1
    return checks


if __name__ == "__main__":
    for v, n, edges in systems():
        print("cap identities, nested pairs, local estimates", cap(v, n, edges))
        print("projected contacts", projected(v, n, edges))
