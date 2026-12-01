"""Replay the rational three-rank upper certificate without an optimizer."""

import json
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from math import comb
from pathlib import Path


EDGES = [(x, x | 1 << i) for i in range(3) for x in range(8) if not x >> i & 1]
EDGE_INDEX = {edge: i for i, edge in enumerate(EDGES)}
SQUARES = []
for i, j in combinations(range(3), 2):
    other = next(k for k in range(3) if k not in (i, j))
    for x in (0, 1 << other):
        y, z = x | 1 << i, x | 1 << j
        top = y | 1 << j
        indices = tuple(EDGE_INDEX[edge] for edge in ((x, y), (x, z), (y, top), (z, top)))
        SQUARES.append((x.bit_count(), indices))

PERMUTATIONS = []
for axes in permutations(range(3)):
    vertices = [sum(1 << axes[i] for i in range(3) if x >> i & 1) for x in range(8)]
    PERMUTATIONS.append([EDGE_INDEX[vertices[x], vertices[y]] for x, y in EDGES])


def cube_orbits(shift):
    allowed = sum(1 << i for i, (x, _) in enumerate(EDGES) if 0 <= shift + x.bit_count() < 3)
    for mask in range(1 << len(EDGES)):
        if mask & ~allowed:
            continue
        if any(all(mask >> i & 1 for i in indices) for _, indices in SQUARES):
            continue
        orbit = {
            sum(1 << perm[i] for i in range(len(EDGES)) if mask >> i & 1)
            for perm in PERMUTATIONS
        }
        if mask == min(orbit):
            yield mask, orbit


def extension_flag(mask, x, y, axis):
    other_x, other_y = x ^ (1 << axis), y ^ (1 << axis)
    indices = (
        EDGE_INDEX[other_x, other_y],
        EDGE_INDEX[tuple(sorted((x, other_x)))],
        EDGE_INDEX[tuple(sorted((y, other_y)))],
    )
    flag = sum(((mask >> index) & 1) << i for i, index in enumerate(indices))
    return flag if x >> axis & 1 else flag + 8


def cube_residual(shift, mask, orbit, scale, root_rows, square_rows, kernels):
    residual = Fraction(0)
    if shift == 0:
        residual += sum(
            Fraction((mask >> i) & 1, (3, 6, 3)[x.bit_count()])
            for i, (x, _) in enumerate(EDGES)
        )

    root_total = [0] * 4
    for v in range(8):
        rank = v.bit_count()
        lower = sum((mask >> i) & 1 for i, (_, y) in enumerate(EDGES) if y == v)
        upper = sum((mask >> i) & 1 for i, (x, _) in enumerate(EDGES) if x == v)
        root_total[rank] += root_rows.get((shift, rank, lower, upper), 0)
    residual -= sum(Fraction(val, scale * comb(3, rank)) for rank, val in enumerate(root_total))

    square_total = 0
    for member in orbit:
        for rank, indices in SQUARES:
            shape = sum(((member >> index) & 1) << i for i, index in enumerate(indices))
            square_total += (1 if rank == 0 else -1) * square_rows.get((shift + rank, shape), 0)
    residual -= Fraction(square_total, scale * 3 * len(orbit))

    for down in range(3):
        layer = shift + down
        if not 0 <= layer < 3:
            continue
        total = 0
        for i, (x, y) in enumerate(EDGES):
            if x.bit_count() != down:
                continue
            retained = (mask >> i) & 1
            axis = (x ^ y).bit_length() - 1
            first, second = (extension_flag(mask, x, y, j) for j in range(3) if j != axis)
            total += kernels[layer, retained][first][second]
        # A mixed pair contributes once in each cross block of the matrix.
        residual += Fraction(total * (2 if down == 1 else 1), (3, 6, 3)[down] * scale**3)
    return residual


def moment_residuals(root_rows, scale, mesh=384):
    groups = defaultdict(list)
    for (shift, degree, lower, upper), coefficient in root_rows.items():
        groups[shift + degree].append((degree, lower, upper, coefficient))
    # Precompute the numerators of the binomial probability masses.
    numerators = [
        [[comb(n, k) * a**k * (mesh - a)**(n-k) for k in range(n+1)]
         for n in range(4)]
        for a in range(mesh + 1)
    ]
    result = Fraction(0)
    for level, rows in groups.items():
        lower_grid = range(mesh + 1) if 0 <= level-1 < 3 else (0,)
        upper_grid = range(mesh + 1) if 0 <= level < 3 else (0,)
        upper_bound = max(
            sum(c * numerators[p][d][a] * numerators[q][3-d][b] for d, a, b, c in rows)
            for p in lower_grid for q in upper_grid
        )
        result += Fraction(upper_bound, scale * mesh**3)
        # Unbiased linear interpolation on the grid leaves a second-order error.
        derivative_budget = sum(abs(c) * (d*(d-1) + (3-d)*(2-d)) for d, _, _, c in rows)
        result += Fraction(derivative_budget, 4 * scale * mesh**2)
    return result


def main():
    certificate = json.loads(Path(__file__).with_name("three-rank-certificate.json").read_text())
    scale = certificate["scale"]
    if not isinstance(scale, int) or scale <= 0:
        raise ValueError("Invalid scaling denominator")
    root_rows = {}
    for shift, rank, lower, upper, coefficient in certificate["root"]:
        key = (shift, rank, lower, upper)
        if (
            not (-2 <= shift <= 2 and 0 <= rank <= 3 and 0 <= lower <= rank and 0 <= upper <= 3-rank)
            or key in root_rows
        ):
            raise ValueError(f"Invalid root row {key}")
        root_rows[key] = coefficient
    square_rows = {}
    for layer, shape, coefficient in certificate["square"]:
        key = (layer, shape)
        if not (-1 <= layer <= 2 and 0 <= shape < 16) or key in square_rows:
            raise ValueError(f"Invalid square row {key}")
        square_rows[key] = coefficient
    kernels = {(layer, retained): [[0] * 16 for _ in range(16)] for layer in range(3) for retained in (0, 1)}
    for layer, retained, weight, vector in certificate["edge_psd"]:
        if (layer, retained) not in kernels or weight < 0 or len(vector) != 16:
            raise ValueError("Invalid positive quadratic row")
        kernel = kernels[layer, retained]
        for i, x in enumerate(vector):
            for j, y in enumerate(vector):
                kernel[i][j] += weight * x * y

    cube_total = Fraction(0)
    for shift in range(-2, 3):
        value = max(
            cube_residual(shift, mask, orbit, scale, root_rows, square_rows, kernels)
            for mask, orbit in cube_orbits(shift)
        )
        cube_total += value
    upper_bound = cube_total + moment_residuals(root_rows, scale)
    print(f"Exact upper bound: {upper_bound} ({float(upper_bound):.12f})")
    if upper_bound > Fraction(83, 40):
        raise SystemExit("Certificate did not prove the stated threshold")


if __name__ == "__main__":
    main()
