"""Exact four- and six-port tests for categorical flow transfers."""

from fractions import Fraction
from itertools import permutations, product

from verify_private_bisection_entropy import flows


def magn(value):
    return 1 if value in (1, 4) else -1


def feature(word):
    label = next(i for i, value in enumerate(word) if word.count(value) == 1)
    return label, word[(label + 1) % 3]


def check_four_ports():
    words = [w for w in product(range(1, 5), repeat=4) if sum(w) % 5 == 0]
    # In a conserved word each of the three possible partners of port 0
    # specifies a complete pairing by requiring only the first pair sum.
    pairings = [set(w for w in words if (w[0] + w[j]) % 5 == 0) for j in (1, 2, 3)]
    for column in [set(words), *pairings]:
        totals = [len(p & column) for p in pairings]
        equal = len((pairings[1] | pairings[2]) & pairings[0] & column)
        assert 15 * equal == 8 * totals[0] + 3 * sum(totals[1:]) - 2 * len(column)
        ratio_counts = {
            r: sum(w[2] == r * w[0] % 5 for w in pairings[0] & column)
            for r in (2, 3)
        }
        assert ratio_counts[2] == ratio_counts[3]


def check_signed_matrix_and_reversal():
    words = [w for w in product(range(1, 5), repeat=3) if sum(w) % 5 == 0]
    for x, y in product(words, repeat=2):
        i, a = feature(x)
        j, b = feature(y)
        equal_magnitudes = magn(a) == magn(b)
        u = 0
        correction = 0
        correlations = {}
        for left, right in product(range(3), repeat=2):
            equal = int(x[left] == y[right])
            opposite = int((x[left] + y[right]) % 5 == 0)
            same_index = int(left == right)
            correlations[left, right] = 2 * (equal + opposite) - 1
            u += (1 + same_index) * correlations[left, right]
            correction += (1 - 5 * same_index) * (equal - opposite)
        for first, second in product(range(3), repeat=2):
            four_d = sum(z for (k, h), z in correlations.items() if k != first and h != second)
            expected = magn(a) * magn(b) if (first, second) == (i, j) else 0
            assert four_d == 4 * expected
        twice_l_minus_u = 2 * (int(x == y) + Fraction(correction, 20)) - Fraction(u, 4)
        assert twice_l_minus_u == int(i == j and not equal_magnitudes)


def triangle_word(triangle, assignment):
    return tuple(
        (assignment[triangle[(i + 1) % 3]] - assignment[triangle[i]]) % 5
        for i in range(3)
    )


def check_cover_triangles():
    first = (0, 1, 2)
    for second in [(0, 1, 3), (0, 3, 4)]:
        labels = {
            feature(triangle_word(second, coloring))[0]
            for coloring in permutations(range(5))
            if coloring[:3] == first
        }
        assert len(labels) == 2


def check_petersen():
    edges = (
        [(i, (i + 1) % 5) for i in range(5)]
        + [(i, i + 5) for i in range(5)]
        + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    )
    cap_edges = [
        [(j, 1 if v == a else -1) for j, (a, b) in enumerate(edges) if v in (a, b)]
        for v in (0, 2)
    ]
    signed = [[0] * 3 for _ in range(3)]
    ratios = {(i, j): [0] * 4 for i, j in product(range(3), repeat=2)}
    # Exponent k means that the output/input ratio is (-2)^k modulo five.
    exponents = {pow(3, k, 5): k for k in range(4)}
    total = 0
    for flow in flows(10, edges):
        (i, a), (j, b) = [
            feature(tuple(sign * flow[k] % 5 for k, sign in marked))
            for marked in cap_edges
        ]
        signed[i][j] += magn(a) * magn(b)
        ratios[i, j][exponents[b * pow(a, -1, 5) % 5]] += 1
        total += 1
    assert total == 240 and signed == [[0, 8, 8], [8, -8, -16], [8, -16, -8]]
    assert 3 * sum(abs(z) for row in signed for z in row) == total
    for (i, j), (one, imag, minus_one, minus_imag) in ratios.items():
        real_part = one - minus_one
        imag_part = imag - minus_imag
        lower_bound = max(2 * abs(real_part) - signed[i][j], 2 * abs(imag_part) + signed[i][j])
        assert lower_bound == sum(ratios[i, j])
        assert sum(count > 0 for count in ratios[i, j]) == 3


if __name__ == "__main__":
    check_four_ports()
    check_signed_matrix_and_reversal()
    check_cover_triangles()
    check_petersen()
    print("Four-port identities and 144 signed-matrix and reversal tests passed.")
    print("Both distinct cover triangles vary. Petersen signed mass is exactly 1/3.")
