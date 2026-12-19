"""Certify the angular separation used for torsion twists of the golden ratio."""

from fractions import Fraction


def main():
    radius_inverse = Fraction(34, 55)
    mesh_denominator = 2000
    last_index = 1620
    truncation = 18
    maximum = Fraction(0)
    for index in range(last_index + 1):
        t = Fraction(index, mesh_denominator)
        previous, current = 1, t
        weight = radius_inverse
        partial_sum = Fraction(0)
        for _ in range(truncation):
            partial_sum += weight * abs(current)
            previous, current = current, 2 * t * current - previous
            weight *= radius_inverse
        maximum = max(maximum, partial_sum)

    derivative_bound = (
        radius_inverse * (1 + radius_inverse) / (1 - radius_inverse) ** 3
    )
    mesh_error = derivative_bound / (2 * mesh_denominator)
    tail_bound = radius_inverse ** (truncation + 1) / (1 - radius_inverse)
    assert maximum < Fraction(99, 100)
    assert derivative_bound < 18
    assert tail_bound < Fraction(1, 3000)
    assert maximum + mesh_error + tail_bound < 1
    print(f"Certified {last_index + 1} rational grid points and the full interval.")


if __name__ == "__main__":
    main()
