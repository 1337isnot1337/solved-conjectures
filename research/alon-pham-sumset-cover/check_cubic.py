"""Check local steps of the cubic witness bounds by exact counts."""

from itertools import product
from random import Random


def expansion(bits, dim):
    """Multilinear coefficients by subset inversion."""
    coef = [(bits >> x) & 1 for x in range(1 << dim)]
    for j in range(dim):
        for x in range(1 << dim):
            if x & (1 << j):
                coef[x] ^= coef[x ^ (1 << j)]
    return coef


def degree(bits, dim):
    coef = expansion(bits, dim)
    return max((x.bit_count() for x, c in enumerate(coef) if c), default=-1)


def sign_sum(table, region):
    return region.bit_count() - 2 * (region & table).bit_count()


def check_faces():
    # Every cubic in three variables that accepts 111.
    whole = 255
    functions = range(128, 256)
    deg = {f: degree(f, 3) for f in functions}
    forms = {}
    for f in functions:
        coef = expansion(f, 3)
        forms[f] = {
            sum(1 << j for j in range(3) if not (u >> j) & 1 and coef[u | (1 << j)])
            for u in range(8) if u.bit_count() == deg[f] - 1
        }
    disjoint = forced = both_low = complements = quadratic = leading = 0
    for i in range(3):
        bit = sum(1 << x for x in range(8) if x & (1 << i))
        face = whole ^ bit
        for f, g in product(functions, repeat=2):
            if f & g & face:
                continue
            disjoint += 1
            if degree(f & g, 3) == deg[f] + deg[g]:
                assert 1 << i in span(forms[f] | forms[g])
                leading += 1
            if not (f & face and g & face):
                forced += 1
            elif min(abs(sign_sum(p, face)) for p in (f, g)) * 16 >= 4:
                both_low += 1
            else:
                assert 16 * sign_sum(f ^ g, face) <= -3 * 4
            if max(abs(sign_sum(p, face)) for p in (f, g)) * 32 < 4:
                assert (f ^ g) & face == face
                complements += 1
            if max(deg[f], deg[g]) <= 2:
                assert sign_sum(bit, f & g) == -(f & g).bit_count()
                correlations = [abs(sign_sum(bit ^ h, whole)) for h in (0, f, g, f ^ g)]
                assert max(correlations) >= (f & g).bit_count()
                quadratic += 1
    assert disjoint == 3 * 3**4 * 2**6
    assert min(forced, both_low, complements, quadratic) > 0
    assert 0 < leading < disjoint
    return disjoint, forced, both_low, complements, quadratic, leading


def span(basis):
    xs = [0]
    for v in basis:
        xs += [x ^ v for x in xs]
    return xs


def sample_basis(rng, dim, size):
    basis = []
    while len(basis) < size:
        v = rng.randrange(1 << dim)
        if v not in span(basis):
            basis.append(v)
    return basis


def check_cosets():
    rng = Random(1376)
    dim = 6
    domain = range(1 << dim)
    monomials = [a for a in domain if a.bit_count() <= 3]

    def cubic():
        terms = [a for a in monomials if rng.randrange(2)]
        return [sum(x & a == a for a in terms) % 2 for x in domain]

    drops = retained = 0
    for _ in range(48):
        root, left, right = cubic(), cubic(), cubic()
        flats = []
        for f in (left, right):
            h = span(sample_basis(rng, dim, 3))
            while True:
                vals = [degree(sum((root[y ^ v] ^ f[y ^ v]) << j
                                   for j, v in enumerate(h)), 3) for y in domain]
                assert all(v <= 2 for v in vals) or all(v == 3 for v in vals)
                if vals[0] <= 2:
                    drops += 1
                    flats.append(set(h))
                    break
                retained += 1
                h = span(sample_basis(rng, dim, 3))
        common = flats[0] & flats[1]
        for j in range(dim):
            phase = [(-1) ** (left[x] ^ right[x] ^ ((x >> j) & 1)) for x in domain]
            totals = [sum(phase[y ^ h] for h in common) for y in domain]
            assert sum(totals) == len(common) * sum(phase)
            assert sum(map(abs, totals)) >= len(common) * abs(sum(phase))
    assert drops and retained
    return drops, retained, 48 * dim


if __name__ == "__main__":
    print("Disjoint, forced, both biased, complements, quadratic, leading:", check_faces())
    print("Drops, retained cubic terms, phase averages:", check_cosets())
