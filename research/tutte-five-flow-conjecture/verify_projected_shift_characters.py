"""Check signed-parity spin projections and the conditional girth constants."""

from fractions import Fraction
from itertools import combinations, product
from math import prod

from verify_equivariant_cover_counts import count_stars, tree_data
from verify_untwisted_sign_coefficients import cycle_union, kernel


def circuit_gauge(edges, chosen, parity):
    """Make edge signs positive on the selected circuits, or detect an odd one."""
    incident = {}
    for label in chosen:
        u, v = edges[label]
        incident.setdefault(u, []).append((v, label))
        incident.setdefault(v, []).append((u, label))
    gauge = {}
    phase = 0
    for start in incident:
        if start in gauge:
            continue
        vertex, previous = start, None
        gauge[start] = 1
        while True:
            other, label = next(item for item in incident[vertex] if item[1] != previous)
            phase += parity[label] if edges[label][0] == vertex else -parity[label]
            sign = gauge[vertex] * (-1)**parity[label]
            if other == start:
                if sign != 1:
                    return None, None
                break
            gauge[other] = sign
            vertex, previous = other, label
    signs = [(-1)**mark * gauge.get(u, 1) * gauge.get(v, 1)
             for mark, (u, v) in zip(parity, edges, strict=True)]
    assert all(signs[e] == 1 for e in chosen) and phase % 2 == 0
    return signs, (-1)**(phase // 2 % 2)


def verify_projections(n, edges):
    stars, order, parent, _, chords = tree_data(n, edges)
    law, _ = count_stars(n, edges, stars, order, parent, chords)
    spins = list(product((-1, 1), repeat=n))
    vectors = list(product((0, 1), repeat=len(chords)))
    characters = [(bits, *cycle_union(bits, edges, order, parent, chords)) for bits in vectors]
    tests = 0
    for parity in vectors:
        counts = {tuple(a // 2 for a in shift): count for shift, count in law.items()
                  if tuple(a % 2 for a in shift) == parity}
        mass = sum(counts.values())
        marks = [0] * len(edges)
        for e, bit in zip(chords, parity, strict=True):
            marks[e] = bit
        denominator = sum(prod(3-(-1)**p*s[u]*s[v] for p, (u, v)
                               in zip(marks, edges, strict=True)) for s in spins)
        for bits, chosen, cycles in characters:
            actual = sum(count * (-1)**sum(a*b for a, b in zip(bits, half, strict=True))
                         for half, count in counts.items())
            signs, phase = circuit_gauge(edges, chosen, marks)
            if signs is None:
                assert actual == 0
            else:
                outside = [(u, v, signs[i]) for i, (u, v) in enumerate(edges)
                           if i not in chosen]
                numerator = sum(prod(3-sign*s[u]*s[v] for u, v, sign in outside)
                                * prod(kernel(cycle, s) for cycle in cycles) for s in spins)
                numerator *= phase * (-1)**len(chosen) * 2**len(cycles)
                assert numerator * mass == actual * denominator
            tests += 1
    print(f"{n} sites: {tests} exact conditional sign coefficients checked.")


def verify_bounds():
    b = Fraction(1)
    for _ in range(5):
        b = (2*b/3) / (1+(b/3)**2)
    bond = 1-b*b/3
    # L^22 = 4*(2/3)^11 / bond^22 at the worst allowed girth.
    L22 = 4 * Fraction(2, 3)**11 / bond**22
    assert L22**3 < Fraction(2, 3)**22 and L22 < Fraction(7, 8)**22
    assert 255*Fraction(7, 12)**11 < 1
    unbuffered22 = 4 * Fraction(2, 3)**11 * Fraction(12, 11)**22
    assert 255**22 * unbuffered22**20 * Fraction(2, 3)**264 < 1
    assert 255**22 * unbuffered22**60 * Fraction(2, 3)**132 < 1
    for size, target in ((20, 31), (31, 47), (47, 60)):
        degree = 3 - Fraction(11, size)
        assert 1 + degree*sum((degree-1)**i for i in range(5)) > target-1
    # p=(3+sqrt(33))/9 > 97/100 and |n|/p<1/3 is sqrt(33)<6.
    assert (9*Fraction(97, 100)-3)**2 < 33 < 6**2
    assert 510**2*Fraction(8, 27)**11 < Fraction(97, 100)**22*(1-Fraction(1, 3)**11)**2
    print("Both eight-direction margins and their girth and transfer bounds passed.")


if __name__ == "__main__":
    verify_bounds()
    verify_projections(4, list(combinations(range(4), 2)))
    verify_projections(6, [(u, v) for u in range(3) for v in range(3, 6)])
