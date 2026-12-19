#!/usr/bin/env python3
"""Replay the spatial restrictions on a balanced profile of peak at most 0.380636."""

import argparse
import json
import sys
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from statistics import median
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_offset_bound as prior


PEAK = F("0.380636")
BUDGET = F("0.000000196")
# Symmetric test vector on the 501 mean cells. Entries have denominator 2048.
HALF = (
    1024, 2048, 2048, 2048, 2048, 2048, 2048, 2048, 2048, 2048, 2048, 2048,
    2048, 2048, 2048, 2048, 2048, 2048, 2048, 2048, 2048, 2048, 2048, 2048,
    2048, 2048, 2048, 2048, 2048, 2048, 2048, 2048, 2048, 2048, 2048, 2048,
    2048, 2048, 2048, 2048, 2048, 2048, 2048, 2048, 2048, 2048, 2048, 2048,
    2048, 2048, 2048, 2048, 2048, 2035, 2048, 2048, 2048, 2048, 2048, 2048,
    1981, 1922, 2048, 1740, 632, 2047, 2048, 394, 560, 87, -911, -1880,
    -2048, -2027, -2048, -2048, -2048, -1931, -1925, -2048, -1960, -2048, -1516, -247,
    8, -1745, -2048, -977, 357, -1618, -962, -1147, -1359, 1080, 851, 1003,
    -152, 714, -797, -1332, -145, -698, 437, -362, -670, 911, 1640, 1496,
    145, 146, -877, 80, 1066, -84, 227, 706, 2048, 2048, 2048, 2048,
    2048, 2048, 2048, 1561, 1007, 1710, 2048, 1870, 1138, 1125, 986, 1366,
    771, 177, -539, -2046, -811, -842, -1003, -2048, -1468, -1787, -2048, -567,
    -1664, -2048, -2048, -1081, -1907, -887, 53, -1192, -1217, -724, -1031, -1705,
    -1325, -1507, -2048, -1479, -1305, -1277, -582, -718, -2048, -2048, -1437, -2048,
    -2048, -1643, -1337, -39, 1519, 404, 1780, 2048, 2048, 2048, 2048, 2048,
    2042, 1016, -1810, 423, 158, -559, -879, -1704, -1901, 771, 1261, -700,
    -290, -872, -450, -378, -1321, -2048, -2024, -2048, -1435, -724, -1415, -863,
    -375, -448, -261, -688, -1606, -1985, -2048, -2048, -2048, -2048, -2048, -2048,
    -2048, -2048, -2048, -2048, -2048, -2048, -2048, -2048, -2048, -2048, -2048, -2048,
    -2048, -2048, -2048, -2048, -2048, -2048, -2048, -2048, -2048, -2048, -2048, -2048,
    -2048, -2048, -2048, -1968, -1844, -1488, -1148, -775, -532, -429, -347,
)


def tangent_bound(matrix, scale, weights, ordinates):
    """Minimize a supporting affine function over the balanced mean-cell box."""
    numerators = (*ordinates, *ordinates[-2::-1])
    n = len(numerators) - 1
    prior.require(n == 500 and len(matrix) == n+3, "wrong tangent dimension")
    products = [sum(a*b for a, b in zip(row[2:], numerators)) for row in matrix[2:]]
    denominator = 2048
    intercept = F(matrix[0][0], scale) + sum(weights) - F(
        sum(a*b for a, b in zip(numerators, products)), scale*denominator**2)
    gradient = [F(2*(matrix[0][i+2]*denominator+prod), scale*denominator) - wt
                for i, (prod, wt) in enumerate(zip(products, weights))]
    shift = median(gradient)
    return intercept - sum(abs(g-shift)*(F(1, 2) if i in (0, n) else 1)
                           for i, g in enumerate(gradient))


def check_translation_identities():
    count = 0
    for steps in product((F(0), F(1, 2), F(1)), repeat=6):
        if sum(steps) != 3:
            continue
        count += 1
        variance = [v*(1-v) for v in steps]
        variation = sum(abs(v-w) for v, w in zip(steps[1:], steps))
        for k in range(1, 7):
            pairs = list(zip(steps, steps[k:]))
            forward = sum(v*(1-w) for v, w in pairs)
            backward = sum(w*(1-v) for v, w in pairs)
            energy = sum((v-w)**2 for v, w in pairs)
            prior.require(forward-backward == sum(steps[:k])-sum(steps[-k:]),
                          "reflected mass sign")
            prior.require(forward+backward == 2*sum(variance)-sum(variance[:k])
                          - sum(variance[-k:])+energy, "translation identity")
            prior.require(energy <= k*variation, "translation variation bound")
    print("Checked the translation and reflection identities on", count, "balanced step profiles.")


def verify(directory):
    # Authenticate the source, replay its 19 leaves, and check the reference
    # residual on the entire central-overlap interval before using its slack.
    prior.verify(directory)
    import verify_lower_pure_h_v4 as source
    leaf = json.loads((directory / "cert_global_pure_h_v4.json").read_bytes())["leaves"][0]
    n = leaf["n"]
    mu = list(map(F, leaf["mu"]))
    mass = sum(max(0, v)*(F(1, 2) if i in (0, 2*n) else 1) for i, v in enumerate(mu))
    prior.require(4*mass*(PEAK-prior.TARGET) < BUDGET, "insufficient slack budget")

    theta = F(leaf["v4_subadd"]["theta"])
    excess = [max(0, F(v)-theta) for v in leaf["lam"]]
    edges = [*range(1, 53), *range(448, 500)]
    center = list(range(240, 261))
    edge_weight = F("0.00001")
    tip_weight = F("0.0004")
    guard_weight = F("0.00000033")
    center_weight = F("0.00000039")
    prior.require(min(excess[i] for i in edges) > edge_weight and
                  min(excess[1], excess[499]) > tip_weight, "edge weights")
    prior.require(min(excess[238:263]) > guard_weight and
                  min(excess[i] for i in center) > center_weight, "center weights")
    prior.require(BUDGET/edge_weight < F(1, 3) and BUDGET/guard_weight < F(2, 3),
                  "a sliding mean could cross zero")
    tips = F("0.063")
    prior.require(8*BUDGET/tip_weight < tips*tips, "wrong end-window deficit")
    row = leaf["boundary_rlt_cuts"][0]
    prior.require(row[:3] == [0, n, -1] and F(row[3])*(F(1, 3)-tips/2) > BUDGET,
                  "mixed end colors escaped the boundary row")
    prior.require((tips+BUDGET/edge_weight)/n < F(1, 6000) and
                  BUDGET/(n*center_weight) < F(1, 990), "physical mass bounds")
    pair_weight = min(min(mu[n-j], mu[n+j]) for j in range(33, 197))
    prior.require(pair_weight > F(1, 1000) and F(2,n)*BUDGET/(4*pair_weight)
                  < F(196, 10**9), "reflection integral")
    ninth = min(mu[n-9], mu[n+9])
    prior.require(ninth > 0, "ninth lag pair is unavailable")
    separation = (min(52*F(7, 500), 2*PEAK-2*F(7, 200))
                  - F(1, 6000) - BUDGET/(4*ninth))
    prior.require(separation > F(69, 100) and F(69, 100)/(9*F(2, n)) == F(115, 6),
                  "translation energy or variation bound")

    selected = set(edges + center)
    weights = [v if i in selected else F(0) for i, v in enumerate(excess)]
    check_pd = source.v3.exact_int_prove_pd
    receipts = []

    def inspect(matrix, scale, label):
        proof = check_pd(matrix, scale, label)
        bound = tangent_bound(matrix, scale, weights, HALF)
        prior.require(bound > F(9, 10**6) > BUDGET, "common-color branch survived")
        prior.require(tangent_bound(matrix, scale, weights, (0,)*len(HALF)) < BUDGET,
                      "zero tangent unexpectedly certifies the branch")
        receipts.append(bound)
        return proof

    with patch.object(source.v3, "exact_int_prove_pd", inspect):
        source.v3.verify_leaf_pure_h(source._strip_v4_keys(leaf))
    prior.require(len(receipts) == 1, "missing tangent replay")
    print("Same-color branch lower bound >=", source.v3.frac_floor_decimal_str(receipts[0], 14))
    print("Allowed budget <", BUDGET, ". Zero-vector rejection passed.")
    print("Confirmed opposite end/center colors and both minority-mass bounds.")
    print("Reflection integral on [33/250, 196/250] is below 0.000000196.")
    print("Mean squared translation difference exceeds 0.69. Total variation exceeds 115/6.")
    check_translation_identities()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help="pinned c1b_lower_v4_joint directory")
    verify(parser.parse_args().upstream.resolve())
