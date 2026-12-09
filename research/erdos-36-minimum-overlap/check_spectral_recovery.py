#!/usr/bin/env python3
"""Verify the first-difference estimate on Samar's two reflection blocks for Erdős #36."""

import argparse
import re
import sys
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_offset_bound import require, verify
from check_transition_counts import source_coefficients


TARGET = Q("0.38063645")
RHO = 1950
TAU = 500
SCALE = 1 << 36


def spin_factor(source, parity, dim):
    """Decode the source factor and retain columns independent of its auxiliary row."""
    pattern = rf"^def pF16_{parity}_(\d+) : List Nat := \[([^\]]*)\]$"
    chunks = re.findall(pattern, source, re.MULTILINE)
    require([int(i) for i, _ in chunks] == list(range((dim + 15)//16)), "factor chunks")
    rows = []
    mask = (1 << 92) - 1
    for chunk, body in chunks:
        fields = body.split(", ")
        require(len(fields) == min(16, dim - 16*int(chunk)), "factor chunk length")
        for token in fields:
            require(token.startswith("0x"), "expected hexadecimal packing")
            packed = int(token, 16)
            row = []
            for _ in range(dim):
                limb = packed & mask
                require(limb < 1 << 41, "source limb cap")
                row.append(limb - (1 << 40))
                packed >>= 92
            require(packed == 0 and not any(row[len(rows)+1:]), "unexpected factor shape")
            rows.append(row)
    require(len(rows) == dim, "factor dimension")
    return [row[1:i+1] for i, row in enumerate(rows) if i]


def shifted_matrix(factor, even):
    """Lower triangle of BB^t + 2^36 (tau L - rho W) in physical coordinates."""
    matrix = []
    last = len(factor) - 1
    for i, row in enumerate(factor):
        values = [sum(a*b for a, b in zip(row, other)) for other in factor[:i+1]]
        weight = 1 if even and i == last else 2
        values[i] += SCALE * weight * (2*TAU - RHO)
        if i:
            values[i-1] -= SCALE * 2*TAU
        matrix.append(values)
    return matrix


def check_positive(matrix):
    # Find an integer triangular factor. The independent row-sum test below
    # proves positivity for any proposed factor, regardless of rounding.
    prec_sq = 1 << 32
    guard = SCALE // 4
    factor = []
    for i, row in enumerate(matrix):
        values = []
        for j in range(i):
            previous = factor[j]
            dot = sum(a*b for a, b in zip(values, previous))
            values.append((prec_sq*row[j] - dot) // previous[j])
        pivot = prec_sq * (row[i] - guard) - sum(a*a for a in values)
        require(pivot >= 1, "nonpositive pivot while constructing the witness")
        values.append(isqrt(pivot))
        factor.append(values)

    margins = [0]*len(matrix)
    for i, row in enumerate(matrix):
        for j in range(i+1):
            dot = sum(a*b for a, b in zip(factor[i], factor[j]))
            residual = prec_sq*row[j] - dot
            if i == j:
                margins[i] += residual
            else:
                margins[i] -= abs(residual)
                margins[j] -= abs(residual)
    require(min(margins) > 0, "Gram remainder fails strict diagonal dominance")
    return min(margins)


def check_identities():
    # One nonsymmetric fractional four-cell profile, including both displaced tips.
    profile = [Q(1), Q(1, 4), Q(0), Q(3, 4)]
    n = len(profile)
    norm = energy = central = lag = Q(0)
    # The integrands below are quadratic between offsets 0 and 1.
    for u, w in ((Q(0), Q(1, 6)), (Q(1, 2), Q(2, 3)), (Q(1), Q(1, 6))):
        red = [u*b + (1-u)*a for a, b in zip([0]+profile, profile+[0])]
        cap = [u] + [Q(1)]*(n-1) + [1-u]
        blue = [c-a for c, a in zip(cap, red)]
        z = [a-b for a, b in zip(red, blue)]
        e = [(z[i]+z[n-i])/2 for i in range(n//2)] + [z[n//2]]
        o = [(z[i]-z[n-i])/2 for i in range(n//2)] + [Q(0)]
        phase_norm = sum(a*a for a in z)
        phase_energy = sum((a-b)**2 for a, b in zip([0]+z, z+[0]))
        require(phase_norm == 2*sum(a*a for a in e[:-1]+o[:-1])+e[-1]**2, "norm weights")
        reflected = 2*sum(y[0]**2 + sum((a-b)**2 for a, b in zip(y, y[1:]))
                          for y in (e, o))
        require(reflected == phase_energy, "first-difference weights")
        norm += w*phase_norm
        energy += w*phase_energy
        central += w*Q(2, n)*sum(a*b for a, b in zip(red, blue))
        lag += w*Q(2, n)*sum(red[i]*blue[i+1]+blue[i]*red[i+1] for i in range(n))
    require(norm == n-Q(1, 3)-2*n*central, "coincident-cell normalization")
    require(energy == Q(4, 3)-4*n*central+2*n*lag, "signed first-lag normalization")


def check(leaf, v4):
    n, _, lam, alpha, _, _, mass, pairs, neg, _, base, _ = source_coefficients(leaf)
    source = leaf.read_text()
    scale_match = re.search(r"^def S_nat : Nat := (\d+)$", source, re.MULTILINE)
    require(scale_match and int(scale_match[1]) == 48*n**4*(1 << 40), "source Gram units")
    for parity, dim in (("e", n//2+2), ("o", n//2+1)):
        factor = spin_factor(source, parity, dim)
        margin = check_positive(shifted_matrix(factor, parity == "e"))
        print(f"{parity}: {dim-1} strictly dominant residual rows; least integer margin {margin}")

    leaves = verify(v4)["leaves"]
    require(len(leaves) == 19 and leaves[0]["h_lo_fr"] == 0 and
            leaves[0]["h_hi_fr"] == Q(3, 8000), "v4 interval cover")
    require(min(row["cert_v4_exact_fr"] for row in leaves[1:]) > TARGET, "v4 outer intervals")

    def residual(s, rho, tau):
        gain = 2*s*(2-2*s)/(3*n*n)
        energy = rho*(n-Q(1, 3)-2*n*s) - tau*(Q(4, 3)+8*n*s)
        recover = (alpha*gain + 2*n*min(lam)*s + energy)/4 + neg*s
        recover += sum(pairs[j]*max(0, 2*TARGET-6*j*s) for j in (1, 9))
        return (base + recover)/mass - TARGET

    knots = (Q(0), TARGET/27, TARGET/3, TARGET)
    minimum = min(residual(s, RHO, TAU) for s in knots)
    require(minimum > Q(59, 10**10), "positive scalar contradiction failed")
    require(residual(TARGET/27, 0, 0) < 0, "zero-recovery rejection control failed")
    print("All 19 intervals covered. Least normalized residual:", minimum)
    print("Candidate unrestricted lower bound: 0.38063645")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("samar_leaf0", type=Path)
    parser.add_argument("samar_v4", type=Path)
    args = parser.parse_args()
    check_identities()
    check(args.samar_leaf0, args.samar_v4.resolve())
