#!/usr/bin/env python3
"""Check a phase-dependent supporting functional for unrestricted Erdős #36."""

import argparse
import json
import sys
from fractions import Fraction as F
from itertools import accumulate
from pathlib import Path
from statistics import median
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_offset_bound as prior


PEAK = F("0.3806361")
MAX_BUDGET = F("0.0000006")
NEXT_PEAK = F("0.38063612")
WITNESS = Path(__file__).with_name("continuum-offset-witness.json")


def dot(xs, ys):
    return sum(x*y for x, y in zip(xs, ys, strict=True))


def cut_masses(prefix, n, r, k):
    return [prefix[min(n*r, r*(i+1)-k)] - prefix[max(0, r*i-k)] for i in range(n+1)]


def halves(control):
    a, b, c = control
    left, right = (a+b)/2, (b+c)/2
    mid = (left+right)/2
    return (a, left, mid), (mid, right, c)


def gradient_controls(rows, n, r):
    """Bernstein coefficients of the physical gradient on each test mesh cell."""
    last = None
    pieces = []
    for j in range(n*r):
        # At x=j/r the index is constant on each open phase interval.
        g0 = sum(rows[k][(j+k)//r] + rows[k+1][(j+k)//r]
                 for k in range(r)) / (2*r)
        k = r - 1 - j % r
        i = (j+k)//r
        dl = (rows[k+1][i+1]-rows[k+1][i])/r
        dr = (rows[k][i+1]-rows[k][i])/r
        control = (g0, g0+dl/2, g0+(dl+dr)/2)
        prior.require(last is None or last == g0, "discontinuous physical gradient")
        last = control[2]

        # Independently integrate H times the cut-cell masses of the indicator
        # of this physical fine cell. Both factors are affine on each phase.
        adjoint = F(0)
        for k in range(r):
            u, v = (j+k)//r, (j+k+1)//r
            adjoint += 2*rows[k][u]+rows[k+1][u]+rows[k][v]+2*rows[k+1][v]
        prior.require(sum(control)/3 == adjoint/(6*r), "fine-cell adjoint identity")
        for first in halves(control):
            for second in halves(first):
                pieces.extend(second)
    return pieces


def tangent(matrix, scale, weights, r, denominator, values):
    """Exact lower bound on the full balanced L-infinity ball."""
    n = len(weights)-1
    prior.require(len(matrix) == n+3 and all(len(row) == n+3 for row in matrix),
                  "matrix dimension mismatch")
    prior.require(len(values) == n*r, "wrong test mesh")
    total = r*denominator
    prefix = list(accumulate(values, initial=0))
    masses, products, rows = [], [], []
    for k in range(r+1):
        # Spin integrals on cut cells are these integers divided by total.
        z = cut_masses(prefix, n, r, k)
        mz = [dot(row[2:], z) for row in matrix[2:]]
        delta = F(k, r)-F(1, 2)
        h = [2*(row[0] + delta*row[1] + F(prod, total))/scale - w
             for row, prod, w in zip(matrix[2:], mz, weights, strict=True)]
        masses.append(z)
        products.append(mz)
        rows.append(h)

    energy = F(sum(dot(masses[k], products[k]) + dot(masses[k], products[k+1])
                   + dot(masses[k+1], products[k+1]) for k in range(r)),
               3*r*scale*total**2)
    intercept = F(matrix[0][0], scale) + F(matrix[1][1], 12*scale) + sum(weights) - energy
    controls = gradient_controls(rows, n, r)
    shift = median(controls)
    # Each of the four subpieces has length 1/(4r); each basis weight
    # integrates to one third of that length and is nonnegative throughout.
    loss = sum(abs(value-shift) for value in controls)/(12*r)
    return intercept-loss


def balanced_example(matrix, scale, weights, r, denominator, values):
    """Upper bound the best possible certificate using only the displayed functional."""
    n = len(weights)-1
    size = n*r
    adjusted = values.copy()
    correction = -sum(adjusted)
    j = next(j for j, x in enumerate(values) if abs(x)+abs(correction) < denominator)
    adjusted[j] += correction
    prior.require(sum(adjusted) == 0 and max(map(abs, adjusted)) <= denominator,
                  "example is not a balanced spin")
    moment = F(-2*sum((2*j+1-size)*x for j, x in enumerate(adjusted)), size**2*denominator)
    prior.require(0 <= moment <= F("0.000375"), "example outside binding moment interval")
    prefix = list(accumulate(adjusted, initial=0))
    total = r*denominator
    vs, mvs, zs = [], [], []
    for k in range(r+1):
        z = cut_masses(prefix, n, r, k)
        prior.require(all(v >= 0 for v, w in zip(z, weights, strict=True) if w),
                      "example violates an end sign")
        v = [total, (2*k-r)*(denominator//2), *z]
        vs.append(v)
        mvs.append([dot(row, v) for row in matrix])
        zs.append(z)
    quadratic = F(sum(dot(vs[k], mvs[k])+dot(vs[k], mvs[k+1])+dot(vs[k+1], mvs[k+1])
                      for k in range(r)), 3*r*scale*total**2)
    diagonal = F(sum(dot(zs[k], zs[k])+dot(zs[k], zs[k+1])+dot(zs[k+1], zs[k+1])
                     for k in range(r)), 3*r*total**2)
    s = (n-F(1, 3)-diagonal)/(2*n)
    penalty = sum(weights)-sum(dot(weights, zs[k])+dot(weights, zs[k+1])
                               for k in range(r))/(2*r*total)
    return quadratic+penalty, s, moment, j, correction


def verify(directory):
    original = prior.verify(directory)
    import verify_lower_pure_h_v4 as source

    other_floor = min(row["cert_v4_exact_fr"] for row in original["leaves"][1:])
    prior.require(other_floor > PEAK, "another first-moment interval reaches the trial peak")
    leaf = json.loads((directory/"cert_global_pure_h_v4.json").read_bytes())["leaves"][0]
    n = leaf["n"]
    mu = list(map(F, leaf["mu"]))
    mass = sum(max(0, v)*(F(1, 2) if j in (0, 2*n) else 1) for j, v in enumerate(mu))
    budget = 4*mass*(PEAK-prior.TARGET)
    prior.require(0 < budget < MAX_BUDGET, "budget exceeds the edge-sign allowance")
    high_s, _, _ = prior.minimum_residual(leaf, original["leaves"][0]["cert_exact_fr"],
                                          NEXT_PEAK, prior.variance_gain,
                                          (F(1, 10), prior.CAP))
    prior.require(other_floor > NEXT_PEAK and high_s > 0, "large central overlaps survived")

    theta = F(leaf["v4_subadd"]["theta"])
    edges = {*range(1, 53), *range(448, 500)}
    weights = [max(0, F(v)-theta) if i in edges else F(0)
               for i, v in enumerate(leaf["lam"])]
    edge, tip, tip_loss = F("0.00001"), F("0.0004"), F("0.11")
    prior.require(n == 500 and min(weights[i] for i in edges) > edge and
                  min(weights[1], weights[n-1]) > tip, "insufficient edge weights")
    prior.require(MAX_BUDGET < edge/3 and 8*MAX_BUDGET/tip < tip_loss**2,
                  "edge sign or tip bound failed")
    pair = leaf["boundary_rlt_cuts"][0]
    prior.require(pair[:3] == [0, n, -1] and F(pair[3]) > F("0.000009") and
                  F(pair[3])*(F(1, 3)-tip_loss/2) > MAX_BUDGET,
                  "opposite end signs survived")

    data = json.loads(WITNESS.read_bytes())
    r, denominator, values = data["subcells_per_bin"], data["denominator"], data["numerators"]
    prior.require(r == 4 and denominator == 2**22 and len(values) == n*r and
                  all(type(x) is int and abs(x) <= denominator for x in values), "bad witness")
    prove_pd = source.v3.exact_int_prove_pd
    receipts = []

    def inspect(matrix, scale, label):
        certificate = prove_pd(matrix, scale, label)
        bound = tangent(matrix, scale, weights, r, denominator, values)
        prior.require(bound > budget, "physical tangent did not exclude the proposed peak")
        prior.require(bound < 4*mass*(NEXT_PEAK-prior.TARGET),
                      "inflated-peak rejection control failed")
        zero = tangent(matrix, scale, weights, 1, 1, [0]*n)
        prior.require(zero < budget, "zero witness unexpectedly excludes the proposed peak")
        example = balanced_example(matrix, scale, weights, r, denominator, values)
        prior.require(example[0] < 4*mass*(NEXT_PEAK-prior.TARGET) and example[1] > F("0.22"),
                      "uniform-budget obstruction failed")
        receipts.append((bound, example))
        return certificate

    with patch.object(source.v3, "exact_int_prove_pd", inspect):
        source.v3.verify_leaf_pure_h(source._strip_v4_keys(leaf))
    prior.require(len(receipts) == 1, "binding matrix receipt missing")
    bound, (example, central, moment, j, change) = receipts[0]
    floor = source.v3.frac_floor_decimal_str
    print("Least of the 18 other source floors >=", floor(other_floor, 16))
    print("Continuum supporting bound >=", floor(bound, 18))
    print("Budget <", floor(budget+F(1, 10**18), 18))
    print("Positive margin >=", floor(bound-budget, 18))
    print("Balanced example uses numerator", j, "increased by", change)
    print("Its functional <", floor(example+F(1, 10**18), 18),
          "and its first moment >=", floor(moment, 12))
    print("Its central overlap >=", floor(central, 12), "while the next cap requires S_0 < 0.1.")
    print("Checked continuity and the adjoint identity on all", n*r, "test cells.")
    print("Zero-witness and inflated-peak controls passed. Unrestricted lower bound: 0.3806361")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help="authenticated c1b_lower_v4_joint directory")
    verify(parser.parse_args().upstream.resolve())
