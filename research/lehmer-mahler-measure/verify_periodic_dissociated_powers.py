"""Exact erasure ranks, norm-certified repetitions and finite quotients of power orders."""

from fractions import Fraction
from itertools import product

from verify_signed_support_patterns import power_vectors, remainder


def binary_values(columns):
    """Evaluations in binary-mask order, also when several masks have the same value."""
    values = [tuple(0 for _ in columns[0])]
    for column in columns:
        values.extend([tuple(x+y for x, y in zip(value, column)) for value in values])
    return values


def submasks(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            return
        sub = (sub - 1) & mask


def erasure_rank(modulus, n):
    values = binary_values(power_vectors(n, modulus))
    zero = (0,) * (len(modulus) - 1)
    supports = {sum(1 << i for i, digit in enumerate(word) if digit)
                for word in product((-1, 0, 1), repeat=n) if remainder(word, modulus) == zero}
    worst_distance = 0
    best = 0
    for mask in range(1 << n):
        subsets = list(submasks(mask))
        dissociated = len({values[sub] for sub in subsets}) == len(subsets)
        assert dissociated == all(sub == 0 or sub not in supports for sub in subsets)
        if dissociated and mask.bit_count() > best.bit_count():
            best = mask
        erased = min((mask ^ sub).bit_count() for sub in subsets if sub in supports)
        worst_distance = max(worst_distance, erased)
    assert worst_distance == best.bit_count()
    return best, len(supports)


def repeat_pattern(modulus, mask, n, gap, copies):
    p = n + gap
    indices = [copy*p + j for copy in range(copies) for j in range(n) if mask >> j & 1]
    columns = power_vectors(indices[-1]+1, modulus)
    values = binary_values([columns[i] for i in indices])
    assert len(set(values)) == 1 << (copies*mask.bit_count())
    return len(values)


def minor(matrix, i, j):
    return [row[:j]+row[j+1:] for row_index, row in enumerate(matrix) if row_index != i]


def determinant(matrix):
    if not matrix:
        return 1
    return sum((-1)**j * entry * determinant(minor(matrix, 0, j))
               for j, entry in enumerate(matrix[0]) if entry)


def quotient_map(modulus, h):
    """Represent Z[alpha]/(alpha^h-1) by adj(B)v mod |det B|, exactly."""
    d = len(modulus) - 1
    basis = power_vectors(h+d, modulus)
    matrix = [[basis[h+j][i] - int(i == j) for j in range(d)] for i in range(d)]
    signed_index = determinant(matrix)
    index = abs(signed_index)
    assert index > 0
    adjugate = [[(-1)**(i+j)*determinant(minor(matrix, j, i)) for j in range(d)] for i in range(d)]
    for i in range(d):
        for j in range(d):
            assert sum(adjugate[i][k]*matrix[k][j] for k in range(d)) == signed_index*int(i == j)
    def residue(value):
        return tuple(sum(a*b for a, b in zip(row, value)) % index for row in adjugate)
    return index, residue


def partition(values):
    classes = {}
    for mask, value in enumerate(values):
        classes.setdefault(value, []).append(mask)
    return frozenset(tuple(masks) for masks in classes.values())


def certified_quotient(modulus, n, upper_mahler):
    values = binary_values(power_vectors(n, modulus))
    expected = partition(values)
    assert len(expected) < len(values)  # Genuine field collisions survive the quotient.
    cutoff = n**(len(modulus)-1) * upper_mahler**(n-1)
    for period in range(1, 101):
        index, residue = quotient_map(modulus, period)
        if index > cutoff:
            assert partition(map(residue, values)) == expected
            return period, index, len(expected)
    raise AssertionError('no period met the exact norm bound')


def compress(family, bit):
    """Lower a lone upper member; retain both positions of a full two-point fiber."""
    return frozenset(x ^ bit if (x & bit) and (x ^ bit) not in family else x for x in family)


def xor_sum(left, right):
    return frozenset(x ^ y for x in left for y in right)


def shattered(family, dimension):
    return {s for s in range(1 << dimension) if len({x & s for x in family}) == 1 << s.bit_count()}


def check_cube_compressions(dimension=3):
    points = range(1 << dimension)
    families = [frozenset(x for x in points if encoding >> x & 1)
                for encoding in range(1 << len(points))]
    pairs_checked = 0
    for coordinate in range(dimension):
        bit = 1 << coordinate
        images = {family: compress(family, bit) for family in families}
        for left, lower_left in images.items():
            assert len(lower_left) == len(left)
            assert shattered(lower_left, dimension) <= shattered(left, dimension)
            for right, lower_right in images.items():
                if left <= right:
                    assert lower_left <= lower_right
                combined = xor_sum(left, right)
                assert xor_sum(lower_left, lower_right) <= images[combined]
                pairs_checked += 1
    for family in families:
        down = family
        for i in range(dimension):
            down = compress(down, 1 << i)
        assert all(all(sub in down for sub in submasks(x)) for x in down)
        assert shattered(down, dimension) <= shattered(family, dimension)
    return pairs_checked


def reserved_golden_positions():
    n = 7
    modulus = (-1, -1, 1)
    free = (1 << 0) | (1 << 2) | (1 << 4)
    supports = set()
    lifts = {}
    for word in product((-1, 0, 1), repeat=n):
        if remainder(word, modulus) != (0, 0):
            continue
        support = sum(1 << i for i, x in enumerate(word) if x)
        supports.add(support)
        lifts.setdefault(free & support, word)
    assert set(lifts) == set(submasks(free))
    assert max(s.bit_count() for s in shattered(supports, n)) == free.bit_count()
    for first, second in product(lifts, repeat=2):
        word = lifts[first] + lifts[second]
        actual = sum(1 << i for i, x in enumerate(word) if x)
        assert (actual & (free | (free << n))) == (first | (second << n))
        assert remainder(word, modulus) == (0, 0)
    return n - free.bit_count(), len(lifts)**2


if __name__ == '__main__':
    golden = (-1, -1, 1)
    quartic = (1, -1, -1, -1, 1)
    roots_unity = (1, 1, 1)
    plastic = (-1, -1, 0, 1)
    ranks = []
    masks = {}
    for poly, n in ((golden, 7), (quartic, 6), (plastic, 7), (roots_unity, 6)):
        best, support_count = erasure_rank(poly, n)
        masks[poly] = best
        ranks.append((n, best.bit_count(), support_count))

    # The golden unit phi has conjugate moduli phi and 1/phi. The constant C in
    # the repeating-block norm bound is phi^3, hence C M^(-4)=1/phi<1.
    assert remainder([0]*4 + [-2, 3, -1], golden) == (0, 1)  # (phi-1)(2-phi)phi^4=phi>1.
    assert Fraction(9, 4)**2 > 5  # phi < 13/8.
    golden_repeat = repeat_pattern(golden, masks[golden], 7, 4, 3)

    # The quartic has trace roots (1±sqrt(13))/2. The smaller is in (-2,2),
    # so there are two unit-circle roots. The other root t lies in these bounds.
    trace_lo, trace_hi = Fraction(23, 10), Fraction(231, 100)
    assert (2*trace_lo-1)**2 < 13 < (2*trace_hi-1)**2
    lo, hi = Fraction(17, 10), Fraction(7, 4)
    assert lo+1/lo < trace_lo and trace_hi < hi+1/hi
    # Monotonicity of r+1/r gives lo<lambda<hi, and C=1/(t-2)<10/3.
    assert Fraction(10, 3)*6**2 < lo**11
    quartic_repeat = repeat_pattern(quartic, masks[quartic], 6, 11, 3)

    index, residue = quotient_map(golden, 3)
    values = binary_values(power_vectors(3, golden))
    assert index == 4 and len(partition(map(residue, values))) == 4
    assert values[0] != values[7] and residue(values[0]) == residue(values[7])
    assert values[3] == values[4] and residue(values[3]) == residue(values[4])
    assert len(partition(values)) == 7
    certified = [certified_quotient(golden, 7, Fraction(13, 8)),
                 certified_quotient(quartic, 6, hi)]
    print(f'length, exact erasure rank, number of signed supports: {ranks}')
    print(f'norm-certified three-block subset counts: {golden_repeat}, {quartic_repeat}')
    print('golden period 3 merges 7 field values into 4 quotient values')
    print(f'certified period, quotient index, distinct binary values: {certified}')
    pairs_checked = check_cube_compressions()
    reserved, prescriptions = reserved_golden_positions()
    print(f'{pairs_checked} ordered family pairs and single-coordinate compressions passed in dimension 3')
    print(f'golden length 7 needs {reserved} reserved positions; {prescriptions} two-period prescriptions lifted')
