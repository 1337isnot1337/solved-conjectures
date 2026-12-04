"""Check conditional cycle coefficients and joint sign laws on actual cubic rows."""

from fractions import Fraction
from itertools import combinations, product
from math import prod

from verify_equivariant_cover_counts import count_stars, tree_data


def cycle_union(bits, edges, order, parent, chords):
    chosen = {e for e, bit in zip(chords, bits, strict=True) if bit}
    parity = [0] * len(parent)
    for e in chosen:
        u, v = edges[e]
        parity[u] ^= 1
        parity[v] ^= 1
    for v in reversed(order[1:]):
        if parity[v]:
            w, e = parent[v]
            chosen.add(e)
            parity[w] ^= 1
    assert parity[0] == 0
    adjacency = {}
    for e in chosen:
        u, v = edges[e]
        adjacency.setdefault(u, []).append(v)
        adjacency.setdefault(v, []).append(u)
    assert all(len(nbrs) == 2 for nbrs in adjacency.values())
    cycles = []
    seen = set()
    for u in adjacency:
        if u in seen:
            continue
        group = [u]
        seen.add(u)
        for v in group:
            for w in adjacency[v]:
                if w not in seen:
                    group.append(w)
                    seen.add(w)
        cycles.append(group)
    return chosen, cycles


def kernel(cycle, spin):
    real, imaginary = 1, 0
    for v in cycle:
        real, imaginary = real - 15 * imaginary * spin[v], imaginary + real * spin[v]
    return real


def verify_joint_signs(cycles, chosen, outside, edges, chords, counts, spins, weights,
                       expect_full_support):
    """Compare all joint sign counts with the single expectation on the exterior."""
    circuit_edges = []
    for cycle in cycles:
        vertices = set(cycle)
        group = {e for e in chosen if edges[e][0] in vertices}
        assert len(group) == len(vertices)
        circuit_edges.append(group)
    chord_groups = [[i for i, e in enumerate(chords) if e in group]
                    for group in circuit_edges]
    actual = {}
    for word, count in counts.items():
        signs = tuple((-1)**sum(word[i] for i in group) for group in chord_groups)
        actual[signs] = actual.get(signs, 0) + count
    if expect_full_support:
        assert len(actual) == 2**len(cycles)
    exterior = [prod(row[e] for e in outside) for row in weights]
    local = [[(prod(row[e] for e in group), 2*(-1)**len(cycle)*kernel(cycle, spin))
              for cycle, group in zip(cycles, circuit_edges, strict=True)]
             for spin, row in zip(spins, weights, strict=True)]
    denominator = sum(prod(row) for row in weights)
    mass = sum(counts.values())
    for signs in product((-1, 1), repeat=len(cycles)):
        factor = [prod(base + sign*change for (base, change), sign in
                       zip(entries, signs, strict=True)) for entries in local]
        numerator = sum(weight*value for weight, value in zip(exterior, factor, strict=True))
        assert Fraction(numerator, denominator) == Fraction(
            2**len(cycles)*actual.get(signs, 0), mass)
        independent = prod(3**len(cycle) + (1+2*sign)*(-1)**len(cycle)
                           for cycle, sign in zip(cycles, signs, strict=True))
        assert sum(factor) == len(spins)*independent
    return 2**len(cycles)


def verify_conserving_maps():
    """Find the actual kernel of the socket constraints over F5 for one and two layers."""
    local_rows = [row for row in product(range(1, 5), repeat=3) if sum(row) % 5 == 0]
    for layers in (1, 2):
        words = list(product(range(1, 5), repeat=layers))
        index = {word: position for position, word in enumerate(words)}
        size = 3 * len(words)
        pivots = {}
        for rows in product(local_rows, repeat=layers):
            equation = [0] * size
            for socket, word in enumerate(zip(*rows, strict=True)):
                equation[socket*len(words) + index[word]] = 1
            for column, value in enumerate(equation):
                if not value:
                    continue
                if column not in pivots:
                    inverse = pow(value, -1, 5)
                    pivots[column] = [inverse*x % 5 for x in equation]
                    break
                for j in range(column, size):
                    equation[j] = (equation[j] - value*pivots[column][j]) % 5
        assert size - len(pivots) == layers + 2
        print(f"{layers} layer(s): all socket maps have kernel dimension {layers+2}.")


def verify_short_rings():
    """Evaluate both conditional sign factors at every endpoint bias ±1/sqrt(3)."""
    for g, expected_minimum in [(3, -8), (4, 0), (5, 0), (6, 64), (7, 480)]:
        subsets = []
        for bits in product((0, 1), repeat=g):
            boundary = [i for i in range(g) if bits[i-1] != bits[i]]
            weight = (-1)**sum(bits) * 3**(g - sum(bits) - len(boundary)//2)
            subsets.append((weight, boundary))
        gaps = []
        for signs in product((-1, 1), repeat=g):
            base = sum(weight * prod(signs[i] for i in boundary)
                       for weight, boundary in subsets)
            real, imaginary = 1, 0
            for s in signs:
                real, imaginary = real - 5*s*imaginary, imaginary + s*real
            gap = base - 2*abs(real)
            gaps.append(gap)
            if g == 4:
                assert (gap == 0) == (signs[0] != signs[2] and signs[1] != signs[3])
            if g == 5:
                assert (gap == 0) == (len(set(signs)) == 1)
        assert min(gaps) == expected_minimum
        print(f"{g}-cycle: minimum conditional gap {Fraction(min(gaps), 3**g)}.")


def log_lower_bound(x):
    """Rational lower bound from the odd-power expansion of 2 atanh((x-1)/(x+1))."""
    z = (x-1)/(x+1)
    partial = 2*sum(z**k/k for k in range(1, 14, 2))
    return partial - 2*abs(z)**15/(15*(1-z*z))


def verify_long_rings():
    """Certify the two-edge Jensen estimate uniformly in its three biases."""
    lo, hi = Fraction(577350, 10**6), Fraction(577351, 10**6)
    assert 3*lo**2 < 1 < 3*hi**2
    for i, j, k in product((-1, 1), repeat=3):
        lower = 0
        for x, z in product((-1, 1), repeat=2):
            weight_x = sorted((1+i*x*lo, 1+i*x*hi))
            weight_z = sorted((1+k*z*lo, 1+k*z*hi))
            factor = min(1+x*z*Fraction(1, 9)-j*(x+z)*a/3 for a in (lo, hi))
            log_ratio = log_lower_bound(factor/Fraction(4, 5))
            index = 0 if log_ratio >= 0 else 1
            lower += weight_x[index]*weight_z[index]*log_ratio/4
        assert lower > 0
    # One-edge lower bound, and the comparisons at lengths eight and nine.
    assert Fraction(8, 9)**3/2 > Fraction(5, 6)**6
    two, one, rate_sq = Fraction(4, 5), Fraction(5, 6), Fraction(2, 3)
    assert two**4 > 2*rate_sq**4
    assert (two**4 * one)**2 > 4*rate_sq**9
    assert two > rate_sq
    print("Two-edge Jensen bound > 4/5; all lengths at least eight certified.")


def verify_graph(name, n, edges, rim=None):
    stars, order, parent, tree, chords = tree_data(n, edges)
    full, _ = count_stars(n, edges, stars, order, parent, chords)
    counts = {tuple(k//2 for k in voltage): count for voltage, count in full.items()
              if all(k % 2 == 0 for k in voltage)}
    mass = sum(counts.values())
    all_spins = list(product((-1, 1), repeat=n))
    weights = [[3-s[u]*s[v] for u, v in edges] for s in all_spins]
    denominator = sum(prod(row) for row in weights)
    neighbors = [set() for _ in range(n)]
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    triangle_free = all(neighbors[u].isdisjoint(neighbors[v]) for u, v in edges)
    negative = 0
    joint_tests = 0
    for bits in product(range(2), repeat=len(chords)):
        actual = Fraction(sum(m * (-1)**sum(x*y for x, y in zip(bits, word))
                              for word, m in counts.items()), mass)
        chosen, cycles = cycle_union(bits, edges, order, parent, chords)
        outside = [e for e in range(len(edges)) if e not in chosen]
        num = sum(prod(row[e] for e in outside)*prod(kernel(a,s) for a in cycles)
                  for row, s in zip(weights, all_spins, strict=True))
        prediction = Fraction((-1)**len(chosen)*2**len(cycles)*num, denominator)
        assert prediction == actual
        negative += actual < 0
        if name == "K4" and len(chosen) == 4:
            assert actual == 1
        if len(cycles) >= 2:
            joint_tests += verify_joint_signs(cycles, chosen, outside, edges, chords,
                                             counts, all_spins, weights, triangle_free)
        if triangle_free and len(cycles) == 1:
            assert abs(actual) < 1
        if rim is not None and chosen == set(range(rim)):
            assert Fraction(num, 2**n * 3**len(outside)) == (
                Fraction(4, 3)**rim + Fraction(-2, 3)**rim)
            assert actual < 0
            print(f"{name} rim coefficient {actual}")
    print(f"{name}: {2**len(chords)} conditional coefficients, {negative} negative, "
          f"{joint_tests} joint sign prescriptions.")


if __name__ == "__main__":
    verify_conserving_maps()
    verify_short_rings()
    verify_long_rings()
    verify_graph("K4", 4, list(combinations(range(4), 2)))
    for g in (3, 4, 5):
        prism = ([(i, (i+1)%g) for i in range(g)] +
                 [(g+i, g+(i+1)%g) for i in range(g)] + [(i, g+i) for i in range(g)])
        verify_graph(f"{g}-prism", 2*g, prism, g if g % 2 else None)
