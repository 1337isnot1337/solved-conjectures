"""Check the scalar-phase accounting and the exact one-path bad cut widths."""

from itertools import product


def check_socket_arithmetic():
    for chi, current in product((-1, 1), (-3, -1, 1, 3)):
        heavy = abs(current) == 3
        current_sign = 1 if current > 0 else -1
        scalar_double = next(x for x in (-3, -1, 1, 3) if (x-2*current) % 5 == 0)
        assert (abs(scalar_double) == 3) != heavy
        charges = []
        for phase in (-1, 1):
            old = phase * chi
            change = -2*old if current == -3*old else 0
            charge = 5*old + 15*change - 3*current
            a_times_15 = (6 if heavy else -3) * current_sign
            b_times_15 = (-10 if heavy else 5) * chi
            assert charge == a_times_15 + phase*b_times_15
            charges.append(abs(charge))
        assert sum(charges) == (20 if heavy else 10)


def check_single_path():
    possible = set()
    for width in range(6, 51):
        for positive_ends in range(width+1):
            negative_ends = width-positive_ends
            signed_width = positive_ends-negative_ends
            if signed_width % 3:
                continue
            old = signed_width//3
            assert (old-width) % 2 == 0
            for ends_inside, middle_inside in product(range(3), (0, 1)):
                # Old signs on the two path ends are minus and the middle is plus.
                if middle_inside:
                    if 2-ends_inside > positive_ends:
                        continue
                elif ends_inside > negative_ends:
                    continue
                new = old+2*(ends_inside-middle_inside)
                if 5*abs(new) > 3*width:
                    possible.add((width, ends_inside, middle_inside))
    assert {w for w, _, _ in possible} == {6, 7}
    assert {pattern for pattern in possible if pattern[0] == 7} == {(7, 2, 0)}
    assert all(5*(width+8) <= 9*width for width in (10, 11))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_socket_arithmetic()
    check_single_path()
    print("Socket phase and scalar identities checked; at width seven the only "
          "potential obstruction contains both ends of the path and omits the middle.")
