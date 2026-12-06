"""Exact sector counts, signed correlations and explicit cyclic-cover currents."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod


def tree_data(n, edges):
    stars = [[] for _ in range(n)]
    for e, (u, v) in enumerate(edges):
        stars[u].append(e)
        stars[v].append(e)
    order = [0]
    parent = {0: None}
    for v in order:
        for e in stars[v]:
            a, b = edges[e]
            w = a + b - v
            if w not in parent:
                parent[w] = (v, e)
                order.append(w)
    tree = {item[1] for item in parent.values() if item is not None}
    chords = sorted(set(range(len(edges))) - tree)
    return stars, order, parent, tree, chords


def count_stars(n, edges, stars, order, parent, chords):
    full = Counter()
    witnesses = {}
    for chosen in product(*stars):
        # Outward current is a local scale times 2^{-1} at the exceptional port.
        def exponent(v, e):
            return -(chosen[v] == e)
        scale = [0] * n
        for v in order[1:]:
            w, e = parent[v]
            scale[v] = (scale[w] + exponent(w, e) + 2 - exponent(v, e)) % 4
        voltage = tuple((scale[v] + exponent(v, e) - scale[u] - exponent(u, e) - 2) % 4
                        for e in chords for u, v in (edges[e],))
        full[voltage] += 1
        witnesses.setdefault(voltage, (chosen, scale))
    return full, witnesses


def twisted_count(n, edges, order, parent, chords, voltage):
    # For u->v, outward value at u is x, that at v is -2^k x.
    mult = [1] * len(edges)
    for e, k in zip(chords, voltage, strict=True):
        mult[e] = pow(2, k, 5)
    valid = 0
    for vals in product(range(1, 5), repeat=len(chords)):
        sums = [0] * n
        for e, x in zip(chords, vals, strict=True):
            u, v = edges[e]
            sums[u] += x
            sums[v] -= mult[e] * x
        for v in reversed(order[1:]):
            w, e = parent[v]
            current = -sums[v] % 5
            if not current:
                break
            sums[w] -= current
        else:
            valid += sums[0] % 5 == 0
    return valid


def check_lift(n, edges, chords, voltage, chosen, scale):
    gain = dict(zip(chords, voltage, strict=True))
    # Shifting by -k sheets matches outgoing currents under the factor 2^sheet.
    totals = [[0] * n for _ in range(4)]
    for e, (u, v) in enumerate(edges):
        left = pow(2, (scale[u] - (chosen[u] == e)) % 4, 5)
        right = pow(2, (scale[v] - (chosen[v] == e)) % 4, 5)
        k = gain.get(e, 0)
        for j in range(4):
            h = (j - k) % 4
            a, b = left * 2**j, right * 2**h
            assert (a + b) % 5 == 0
            totals[j][u] += a
            totals[h][v] += b
    assert all(x % 5 == 0 for row in totals for x in row)


def spin_moments(n, active, signs, pair):
    denom = numer = 0
    for spin in product((-1, 1), repeat=n):
        weight = prod(3 + s * spin[u] * spin[v] for (u, v), s in zip(active, signs, strict=True))
        denom += weight
        numer += weight * spin[pair[0]] * spin[pair[1]]
    return Fraction(denom, (2**n)*(3**len(active))), Fraction(numer, denom)


def paths_weight(active, u, v):
    adjacent = {}
    for a, b in active:
        adjacent.setdefault(a, []).append(b)
        adjacent.setdefault(b, []).append(a)
    def visit(a, visited):
        if a == v:
            return Fraction(1)
        return sum((visit(b, visited | {b}) / 3 for b in adjacent.get(a, []) if b not in visited),
                   Fraction(0))
    return visit(u, {u})


def verify(name, n, edges, exhaustive):
    stars, order, parent, tree, chords = tree_data(n, edges)
    full, witnesses = count_stars(n, edges, stars, order, parent, chords)
    r = len(chords)
    parity = Counter()
    for voltage, count in full.items():
        key = tuple(k % 2 for k in voltage)
        parity[key] += count
        assert count <= 4**(r-1)
        assert sum(k != 0 for k in voltage) != 1
    assert len(parity) == 2**r
    for bits, count in parity.items():
        active = [edges[e] for e in sorted(tree)]
        signs = [-1] * len(active)
        z = Fraction(1)
        for e, bit in zip(chords, bits, strict=True):
            old, corr = spin_moments(n, active, signs, edges[e])
            assert old == z
            path_bound = paths_weight(active, *edges[e])
            assert abs(corr) <= path_bound <= Fraction(8, 27)
            s = 1 if bit else -1
            z *= 1 + Fraction(s, 3) * corr
            active.append(edges[e])
            signs.append(s)
        assert z == spin_moments(n, active, signs, edges[0])[0]
        assert count == Fraction(3**n, 2**r) * z
    keys = (product(range(4), repeat=r) if exhaustive else
            [(0,)*r, (2,)*r, (1,)*r, *sorted(full)[::max(1,len(full)//9)]])
    for voltage in keys:
        assert twisted_count(n, edges, order, parent, chords, voltage) == 4 * full[voltage]
        if voltage in full:
            check_lift(n, edges, chords, voltage, *witnesses[voltage])
    print(f"{name}: {sum(full.values())} local choices; every one of {2**r} parity sectors checked.")


if __name__ == "__main__":
    verify("K4", 4, list(combinations(range(4), 2)), True)
    verify("K3,3", 6, [(u, v) for u in range(3) for v in range(3, 6)], True)
    cube = [(v, v ^ bit) for v in range(8) for bit in (1, 2, 4) if v < (v ^ bit)]
    verify("cube", 8, cube, False)
    for m, ratio in ((1024, Fraction(73, 72)),
                     (50, Fraction(9, 8) * (1 - Fraction(2, 3)**10 / 4))):
        assert Fraction(m**m, (m-1)**(m-1)) < ratio**m
    print("Both shattering exponents pass exact integer comparisons.")
