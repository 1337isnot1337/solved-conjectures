"""Check four-cut punctures, ternary boundary support, and matching compatibility."""

from itertools import combinations, product
from math import comb


def cuts_at_most(order, edges, limit):
    """Return one shore per cut, normalized to omit vertex zero."""
    result = {}
    for bits in range(2, 1 << order, 2):
        boundary = tuple((x, y) for x, y in edges if ((bits >> x) ^ (bits >> y)) & 1)
        if len(boundary) <= limit:
            result[bits] = boundary
    return result


def matching_options(vertices):
    if not vertices:
        yield ()
        return
    first, *others = vertices
    for i, second in enumerate(others):
        remainder = others[:i] + others[i + 1:]
        for tail in matching_options(remainder):
            yield ((first, second),) + tail


def internal_responses(edges):
    """Compute all physical divergences by orientation enumeration."""
    responses = set()
    for signs in product((-1, 1), repeat=len(edges)):
        divergence = [0] * 6
        for (x, y), sign in zip(edges, signs):
            divergence[x] += sign
            divergence[y] -= sign
        responses.add(tuple(value % 3 for value in divergence))
    return responses


def shore_table(responses, seam_sign):
    """For every imposed demand, record which labeled interface signs extend."""
    table = {}
    for demand in product(range(3), repeat=6):
        mask = 0
        for i, signs in enumerate(product((-1, 1), repeat=3)):
            required = list(demand)
            for owner, value in zip((1, 2, 3), signs):
                required[owner] = (required[owner] - seam_sign * value) % 3
            if tuple(required) in responses:
                mask |= 1 << i
        table[demand] = mask
    return table


def check_quintic_control():
    # Two copies of K6 with two independent edges deleted are joined by four wires.
    half = [edge for edge in combinations(range(6), 2) if edge not in ((0, 1), (2, 3))]
    host = half + [(x + 6, y + 6) for x, y in half] + [(i, i + 6) for i in range(4)]
    interface = 63 << 6
    assert all(sum(v in edge for edge in host) == 5 for v in range(12))
    assert cuts_at_most(12, host, 4) == {interface: tuple(host[-4:])}
    puncture = [edge for edge in host if edge != (0, 6)]
    assert cuts_at_most(12, puncture, 3) == {interface: tuple(host[-3:])}

    responses = internal_responses(half)
    left, right = shore_table(responses, 1), shore_table(responses, -1)
    subsets = traces = closures = 0
    for k in range(1, 7):
        for terminals in combinations(range(12), 2 * k):
            subsets += 1
            supported = []
            # Fix the first terminal positive to quotient by simultaneous reversal.
            for tail in combinations(terminals[1:], k - 1):
                positive = {terminals[0], *tail}
                demand = [0] * 12
                for site in terminals:
                    demand[site] = 1 if site in positive else 2
                if left[tuple(demand[:6])] & right[tuple(demand[6:])]:
                    supported.append(positive)
            traces += len(supported)
            assert len(supported) * 2**k >= comb(2 * k, k)
            for matching in matching_options(terminals):
                assert any(all((x in positive) != (y in positive) for x, y in matching)
                           for positive in supported)
                closures += 1

    stars = 0
    for terminals in combinations(range(12), 5):
        # A quintic cap has, up to reversal, one minority among its five currents.
        for minority in terminals:
            demand = [0] * 12
            for site in terminals:
                demand[site] = 2 if site == minority else 1
            if left[tuple(demand[:6])] & right[tuple(demand[6:])]:
                stars += 1
                break
        else:
            raise AssertionError(f"no extension for the five-site star on {terminals}")
    print(f"12-vertex four-cut puncture: {subsets} terminal sets, "
          f"{traces} realized projective traces, {closures} matching closures, {stars} quintic stars")


def check_doubling():
    # A triangle, with one port per vertex, has no all-equal three-port trace.
    # The four-trace with equal copies must fail for every duplicated port.
    triangle = [(0, 1), (1, 2), (2, 0)]
    for doubled in range(3):
        owners = [0, 1, 2, doubled]
        supported = set()
        for signs in product((-1, 1), repeat=4):
            for interior in product((-1, 1), repeat=3):
                divergence = [0] * 3
                for v, sign in zip(owners, signs):
                    divergence[v] += sign
                for (x, y), sign in zip(triangle, interior):
                    divergence[x] += sign
                    divergence[y] -= sign
                if all(d % 3 == 0 for d in divergence):
                    supported.add(signs)
        assert len(supported) == 4
        assert all(signs[doubled] != signs[3] for signs in supported)
    print("Missing three-port trace and the two surviving four-port types at all three doublings")


if __name__ == "__main__":
    check_doubling()
    check_quintic_control()
