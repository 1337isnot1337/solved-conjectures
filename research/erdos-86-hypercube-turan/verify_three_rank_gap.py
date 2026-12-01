"""Check a rational feasible point for the three-rank moment relaxation."""

import json
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb
from pathlib import Path

from verify_three_rank_bound import EDGES, SQUARES, cube_orbits, extension_flag


def check_positive_semidefinite(matrix):
    """Use exact Schur complements, including zero pivots."""
    for i, row in enumerate(matrix):
        pivot = row[i]
        if pivot < 0:
            raise ValueError("Negative pivot in a common-edge matrix")
        if pivot == 0:
            if any(row[i+1:]):
                raise ValueError("Zero pivot has a nonzero off-diagonal entry")
            continue
        for j in range(i+1, len(matrix)):
            for k in range(i+1, len(matrix)):
                matrix[j][k] -= row[j] * row[k] / pivot


def binomial_mass(degree, count, parameter):
    return comb(degree, count) * parameter**count * (1-parameter)**(degree-count)


def check_cube_laws(cube_rows, vertex_laws):
    square_laws = defaultdict(Counter)
    edge_matrices = {
        (layer, status): [[Fraction(0) for _ in range(16)] for _ in range(16)]
        for layer in range(3) for status in (0, 1)
    }
    density_sum = Fraction(0)
    for shift in range(-2, 3):
        orbits = dict(cube_orbits(shift))
        if sum(cube_rows[shift].values()) != 1:
            raise ValueError(f"Shift {shift} does not have total mass one")
        vertex_counts = defaultdict(Counter)
        for mask, mass in cube_rows[shift].items():
            if mask not in orbits or mass <= 0:
                raise ValueError(f"Invalid cube pattern at shift {shift}")
            orbit = orbits[mask]
            for member in orbit:
                for rank, indices in SQUARES:
                    shape = sum(((member >> index) & 1) << j for j, index in enumerate(indices))
                    square_laws[shift, rank][shape] += mass / (3 * len(orbit))
            for vertex in range(8):
                rank = vertex.bit_count()
                lower = sum((mask >> j) & 1 for j, (_, b) in enumerate(EDGES) if b == vertex)
                upper = sum((mask >> j) & 1 for j, (a, _) in enumerate(EDGES) if a == vertex)
                vertex_counts[rank][lower, upper] += mass / comb(3, rank)
            for j, (x, y) in enumerate(EDGES):
                down = x.bit_count()
                layer = shift + down
                if not 0 <= layer < 3:
                    continue
                status = (mask >> j) & 1
                probability = mass / (3, 6, 3)[down]
                if shift == 0 and status:
                    density_sum += probability
                axis = (x ^ y).bit_length() - 1
                a, b = (extension_flag(mask, x, y, i) for i in range(3) if i != axis)
                matrix = edge_matrices[layer, status]
                pair_weight = probability if down == 1 else probability / 2
                matrix[a][b] += pair_weight
                matrix[b][a] += pair_weight
        for rank in range(4):
            for lower in range(rank + 1):
                for upper in range(4 - rank):
                    expected = sum(
                        mass * binomial_mass(rank, lower, p) * binomial_mass(3-rank, upper, q)
                        for p, q, mass in vertex_laws[shift + rank]
                    )
                    if vertex_counts[rank][lower, upper] != expected:
                        raise ValueError(f"Inconsistent root counts at shift {shift}, rank {rank}")
    for layer in range(-1, 3):
        if square_laws[layer, 0] != square_laws[layer-1, 1]:
            raise ValueError(f"Inconsistent square marginal in rank {layer}")
    for matrix in edge_matrices.values():
        check_positive_semidefinite(matrix)
    return density_sum


def main():
    candidate = json.loads(Path(__file__).with_name("three-rank-feasible-state.json").read_text())
    mesh = candidate["mesh"]
    if not isinstance(mesh, int) or mesh <= 0:
        raise ValueError("Invalid coordinate grid")
    cube_rows = defaultdict(dict)
    for shift, mask, mass in candidate["cube"]:
        if not -2 <= shift <= 2 or mask in cube_rows[shift]:
            raise ValueError("Invalid or repeated cube row")
        cube_rows[shift][mask] = Fraction(mass)
    vertex_laws = defaultdict(list)
    for layer, a, b, mass in candidate["vertex"]:
        p, q = Fraction(a, mesh), Fraction(b, mesh)
        mass = Fraction(mass)
        if not (-2 <= layer <= 5 and 0 <= p <= 1 and 0 <= q <= 1 and mass > 0):
            raise ValueError("Invalid vertex mixture atom")
        if (p and not 0 <= layer-1 < 3) or (q and not 0 <= layer < 3):
            raise ValueError("Vertex mixture uses an edge rank outside the band")
        vertex_laws[layer].append((p, q, mass))
    for layer in range(-2, 6):
        if sum(mass for _, _, mass in vertex_laws[layer]) != 1:
            raise ValueError(f"Vertex mixture {layer} does not have total mass one")

    density_sum = check_cube_laws(cube_rows, vertex_laws)
    print(f"Feasible density sum: {density_sum} ({float(density_sum):.12f})")
    if density_sum <= Fraction(2073, 1000):
        raise SystemExit("State did not certify the claimed relaxation gap")


if __name__ == "__main__":
    main()
