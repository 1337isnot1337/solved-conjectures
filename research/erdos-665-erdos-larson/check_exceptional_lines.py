"""Exhaustive small-plane checks of the exceptional-line identity."""

from itertools import combinations


def projective_lines(prime):
    """Bit masks for affine lines, their slope points, and the line at infinity."""
    affine_size = prime * prime
    lines = []
    for slope in range(prime):
        for intercept in range(prime):
            points = [x * prime + (slope * x + intercept) % prime for x in range(prime)]
            points.append(affine_size + slope)
            lines.append(sum(1 << point for point in points))
    for x in range(prime):
        vertical = [x * prime + y for y in range(prime)]
        vertical.append(affine_size + prime)
        lines.append(sum(1 << point for point in vertical))
    lines.append(((1 << (prime + 1)) - 1) << affine_size)
    return lines


def plane_size(order):
    return order * order + order + 1


def exhaustive_identity(prime):
    lines = projective_lines(prime)
    whole_plane = (1 << len(lines)) - 1
    checked = equalities = 0
    for retained in range(whole_plane + 1):
        available = [line for line in lines if (line & retained).bit_count() <= 1]
        for offset in range(1, prime):
            if len(available) < 2 * offset:
                continue
            # A representative set of lines for each available offset and point set.
            selected = available[:2 * offset]
            outside = whole_plane ^ retained
            multiplicities = [0] * len(lines)
            empty = sum(line & retained == 0 for line in selected)
            retained_meetings = sum(bool(a & b & retained) for a, b in combinations(selected, 2))
            for line in selected:
                holes = line & outside
                while holes:
                    bit = holes & -holes
                    multiplicities[bit.bit_length() - 1] += 1
                    holes ^= bit
            uncovered = sum(m == 0 and bool(outside & (1 << x)) for x, m in enumerate(multiplicities))
            triple_correction = sum((m - 1) * (m - 2) // 2 for m in multiplicities if m >= 3)
            shift = retained.bit_count() - plane_size(prime - offset)
            budget = offset * offset - shift
            assert budget == empty + retained_meetings + uncovered + triple_correction
            checked += 1
            equalities += budget == 0
    return checked, equalities


def sharp_examples(prime):
    lines = projective_lines(prime)
    whole_plane = (1 << len(lines)) - 1
    examples = 0
    for offset in range(1, prime // 2 + 1):
        # y = mx + m² gives a family of lines with no triple point.
        selected = [lines[m * prime + m * m % prime] for m in range(2 * offset)]
        union = 0
        private_points = 0
        for index, line in enumerate(selected):
            union |= line
            private = line
            for j, other in enumerate(selected):
                if index != j:
                    private &= ~other
            assert private
            private_points |= private & -private
        retained = (whole_plane ^ union) | private_points
        assert retained.bit_count() == plane_size(prime - offset) + offset * offset
        assert all((line & retained).bit_count() == 1 for line in selected)
        assert min((line & retained).bit_count() for line in lines if line not in selected) >= prime + 1 - 2 * offset
        examples += 1
    return examples


if __name__ == "__main__":
    for prime in (2, 3):
        checked, equalities = exhaustive_identity(prime)
        print(f"Order {prime}: {checked} point-set/offset pairs, {equalities} equalities")
    print("Sharp configurations:", sum(sharp_examples(p) for p in (3, 5, 7, 11, 17, 31)))
