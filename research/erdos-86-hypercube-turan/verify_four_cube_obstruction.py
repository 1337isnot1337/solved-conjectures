"""Replay two four-cube inequalities violated by the three-cube state."""

import json
from fractions import Fraction
from pathlib import Path

from verify_three_rank_bound import EDGES, cube_orbits


NEGATIVE_ORBIT = 1982
# The two sides list the positive orbit coefficients for each four-cube shift.
POSITIVE_ORBITS = {
    -1: ({614, 652, 684, 686, 1678, 2190, 2222}, {413, 430, 740, 2459}),
    0: ({413, 822, 1014, 2459}, {54, 341, 343, 359, 614, 629, 822}),
}

FOUR_EDGES = [(x, x | 1 << i) for i in range(4) for x in range(16) if not x >> i & 1]
FOUR_INDEX = {edge: j for j, edge in enumerate(FOUR_EDGES)}


def face_positions(axis, side):
    free = [j for j in range(4) if j != axis]
    corners = [
        (side << axis) | sum(1 << j for i, j in enumerate(free) if x >> i & 1)
        for x in range(8)
    ]
    return tuple(FOUR_INDEX[corners[x], corners[y]] for x, y in EDGES)


FACES = [(side, face_positions(axis, side)) for axis in range(4) for side in (0, 1)]


def lift(mask, positions):
    return sum(1 << p for i, p in enumerate(positions) if mask >> i & 1)


def restrict(mask, positions):
    return sum(((mask >> p) & 1) << i for i, p in enumerate(positions))


def vertical_options(shift):
    allowed = sum(1 << x for x in range(8) if 0 <= shift + x.bit_count() < 3)
    for slots in range(256):
        if slots & ~allowed:
            continue
        conflict = sum(1 << j for j, (x, y) in enumerate(EDGES) if (slots >> x) & (slots >> y) & 1)
        yield slots, conflict


def verify_inequality(shift, masses):
    # The negative face is on the side whose three-cube shift is zero.
    side = -shift
    other_orbits = ({}, {})
    for b in (0, 1):
        for representative, orbit in cube_orbits(shift + b):
            if (shift + b, representative) in masses:
                for member in orbit:
                    other_orbits[b][member] = representative
    if other_orbits[side].get(NEGATIVE_ORBIT) != NEGATIVE_ORBIT:
        raise ValueError("The distinguished orbit is absent")
    weights = (
        {mask: int(orbit in POSITIVE_ORBITS[shift][0]) for mask, orbit in other_orbits[0].items()},
        {mask: int(orbit in POSITIVE_ORBITS[shift][1]) for mask, orbit in other_orbits[1].items()},
    )
    for member, representative in other_orbits[side].items():
        if representative == NEGATIVE_ORBIT:
            weights[side][member] = -1

    # A cube with any unsupported face has total at least zero, using penalty
    # four and the fact that all negative faces are on one side.
    # Otherwise move one negative face to the final axis and make it canonical.
    positions = (face_positions(3, 0), face_positions(3, 1))
    fixed = lift(NEGATIVE_ORBIT, positions[side])
    options = tuple(vertical_options(shift))
    checked = 0
    for opposite in other_orbits[1-side]:
        facets = fixed | lift(opposite, positions[1-side])
        common = NEGATIVE_ORBIT & opposite
        for slots, conflicts in options:
            if conflicts & common:
                continue
            mask = facets | (slots << 24)
            scores = [weights[b].get(restrict(mask, positions)) for b, positions in FACES]
            if None in scores:
                continue
            checked += 1
            if sum(scores) < 0:
                raise ValueError(f"Four-cube mask violates the inequality: {mask}")
    if checked == 0:
        raise ValueError("No supported extensions checked")

    expectation = 4 * sum(
        masses[shift+b, orbit] * (int(orbit in POSITIVE_ORBITS[shift][b]) - int(b == side and orbit == NEGATIVE_ORBIT))
        for b in (0, 1) for orbit in set(other_orbits[b].values())
    )
    print(f"Shift {shift}: checked {checked} supported extensions, state expectation {expectation}")
    if expectation >= 0:
        raise ValueError("Inequality did not separate the proposed state")


def main():
    witness = Path(__file__).with_name("three-rank-feasible-state.json")
    masses = {(r, mask): Fraction(p) for r, mask, p in json.loads(witness.read_text())["cube"]}
    for shift in POSITIVE_ORBITS:
        verify_inequality(shift, masses)


if __name__ == "__main__":
    main()
