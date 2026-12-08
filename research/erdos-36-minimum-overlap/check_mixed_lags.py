#!/usr/bin/env python3
"""Compare necessary fourth-moment inequalities with three published even-profile mixtures."""

import argparse
import hashlib
import json
from fractions import Fraction as Q
from math import lcm
from pathlib import Path


# These data are due to Sonny, GoCheckYourself-Releases commit b6e8efbf82057b813a8c8304c2b886237defc943.
CASES = [
    ('cert_deepest_even_minimax_ceiling.json', 'e2cc74e9e847157a435cf7ea04889a245e425eddd5952b542739e26062e0629d', 91, 13, 386100),
    ('cert_even_3d_champion_n192.json', '1a266c9d188613a5d409ce56e5062384584a3578b84cf2ee1762d1097f02651c', 85, 11, 387518),
    ('cert_even_4d_champion_n192.json', 'c73d2608c944a18fd8d7755001c0c466fcab47280e053af36b2beaf1c3cadc19', 86, 11, 391375),
]


SEPARATING_WEIGHTS = {
    6: 91, 8: 66, 9: 247, 11: 298, 12: 300, 13: 203, 14: 35, 15: 318,
    16: 60, 17: 235, 18: 210, 19: 431, 20: 134, 21: 531, 22: 352, 23: 400,
    24: 279, 25: 173, 26: 441, 27: 175, 28: 215, 29: 258, 30: 66, 31: 299,
    32: 136, 33: 48, 34: 1, 37: 150, 38: 275, 40: 195, 42: 256, 46: 374,
    47: 107, 52: 10, 53: 342, 57: 51, 59: 44, 60: 78, 65: 47, 66: 320,
    68: 90, 69: 104, 74: 172, 75: 62, 78: 317, 79: 44, 80: 267, 82: 433,
    83: 121, 84: 51, 85: 89,
}


def knots(heights):
    """Compute only the coarse knots needed for the fixed weighted polynomial."""
    n = len(heights)
    scale = lcm(*(x.denominator for x in heights))
    values = [int(x*scale) for x in heights]
    indices = {k+d for k in SEPARATING_WEIGHTS for d in (-1, 0, 1)}
    return {k: Q(2*sum(values[i]*(scale-values[i+k]) for i in range(n-k)), n*scale**2)
            for k in indices}


def window(v, k, subdivision, radius):
    count = 2*radius+1
    slope_sum = Q(radius*(radius+1), 2*subdivision)
    return (count*v[k] + slope_sum*(v[k-1]+v[k+1]-2*v[k]))/(count+1)


def separator(v):
    assert len(SEPARATING_WEIGHTS) == 51 and min(SEPARATING_WEIGHTS.values()) > 0
    weighted_sum = Q(0)
    for k, w in SEPARATING_WEIGHTS.items():
        p = window(v, k, 256, 96)
        weighted_sum += w*p*(p-Q(191, 500))
    return weighted_sum/sum(SEPARATING_WEIGHTS.values())


def check_case(directory, filename, digest, count, lag, floor_scaled):
    source = (directory/filename).read_bytes()
    assert hashlib.sha256(source).hexdigest() == digest
    data = json.loads(source)
    assert data['n'] == 192 and data['num_atoms'] == count and data['exact_self_rayleigh_k'] == lag
    half_atoms, nums, den = data['half_atoms_z'], data['weights_num'], data['weights_den']
    assert len(half_atoms) == len(nums) == count and min(nums) > 0 and sum(nums) == den
    mean = second = raw_mean = raw_second = Q(0)
    minimum_excess = Q(1)
    minimum_margin = Q(1)
    for half, numerator in zip(half_atoms, nums, strict=True):
        spins = [Q(x) for x in half]
        assert len(spins) == 96 and sum(spins) == 0 and all(-1 <= x <= 1 for x in spins)
        heights = [(1+x)/2 for x in spins + spins[::-1]]
        excess = abs(Q(1, 96)*sum(heights[48:144]) - Q(1, 2))
        minimum_excess = min(excess, minimum_excess)
        v = knots(heights)
        left, center, right = [v[k] for k in (lag-1, lag, lag+1)]
        value = (17*left+32*center+17*right)/68
        assert value == window(v, lag, 16, 16)
        minimum_margin = min(minimum_margin, separator(v))
        # Directly sum the 33 knots on the grid obtained by dividing each original cell into 16.
        fine_sum = sum((1-Q(j, 16))*center + Q(j, 16)*left for j in range(1, 17))
        fine_sum += center + sum((1-Q(j,16))*center + Q(j,16)*right for j in range(1, 17))
        assert fine_sum/34 == value
        weight = Q(numerator, den)
        mean += weight*value
        second += weight*value**2
        raw_mean += weight*center
        raw_second += weight*center**2
    assert minimum_excess > Q(9, 50)  # exceeds the new 1/16 central-mass restriction
    assert minimum_margin > Q(1, 5000)
    assert mean > 0
    assert raw_second/raw_mean == Q(int(data['exact_self_rayleigh_num']), int(data['exact_self_rayleigh_den']))
    ratio = second/mean
    assert Q(floor_scaled, 10**6) < ratio < Q(floor_scaled+1, 10**6)
    assert second > Q(191, 500)*mean
    print(f'{filename} has {count} atoms and fourth-moment ratio strictly between '
          f'{floor_scaled}/1000000 and {floor_scaled+1}/1000000.')
    print('The same 51-window polynomial exceeds 1/5000 at every atom in this file.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use ordinary Python so the exact assertions run.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('data', type=Path, help='pinned p84 data directory (see mixed-lag-moments.md)')
    directory = parser.parse_args().data
    for case in CASES:
        check_case(directory, *case)
    haugland_window = Q(193, 194)*(Q(380927, 10**6)+Q(50, 49152))
    assert haugland_window == Q(28306652449, 74496000000) < Q(19, 50)
    print('The Haugland projection passes every 193-knot constraint at cap 0.38.')
