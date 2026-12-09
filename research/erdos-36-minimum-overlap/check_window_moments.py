#!/usr/bin/env python3
"""Replay the prefix obstruction, central-mass restriction and window reconstruction."""

import argparse
import hashlib
import json
import sys
from fractions import Fraction as Q
from itertools import accumulate, product
from math import lcm
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_offset_bound as prior
from check_mixed_lags import CASES


CAP = Q(191, 500)
PREFIXES = (33, 66)
COVER = Path(__file__).with_name("prefix-direction-cover.json")


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def segment_average(left, right):
    return (left+right)/2


def segment_square(left, right):
    return (left*left+left*right+right*right)/3


def read_cover():
    data = json.loads(COVER.read_bytes())
    prior.require(data["prefixes"] == list(PREFIXES) and Q(data["cap"]) == CAP,
                  "wrong prefix or cap")
    den = data["multiplier_denominator"]
    prior.require(type(den) is int and den > 0, "wrong multiplier denominator")
    branches = []
    covers = {1: [], -1: []}
    for sign, k, depth, items in data["branches"]:
        prior.require(sign in covers and type(k) is int and type(depth) is int and
                      0 <= depth <= 16 and 0 <= k < 2**depth, "bad direction interval")
        lo, hi = Q(k, 2**depth), Q(k+1, 2**depth)
        weights = {}
        for lag, val in items:
            prior.require(type(lag) is int and 0 <= lag < 192 and lag not in weights and
                          type(val) is int and val > 0, "bad lag multiplier")
            weights[lag] = Q(val, den)
        covers[sign].append((lo, hi))
        branches.append((sign, lo, hi, weights))
    for intervals in covers.values():
        right = Q(0)
        for lo, hi in sorted(intervals):
            prior.require(lo == right, "direction cover has a gap or overlap")
            right = hi
        prior.require(right == 1, "incomplete direction cover")
    return branches


def tent_lags(spin, lag_set):
    """Area-one tent averages at the native grid knots for an even atom."""
    n = len(spin)
    heights = [(1+x)/2 for x in spin]
    den = lcm(*(v.denominator for v in heights))
    a = [int(v*den) for v in heights]
    knots = {}
    for j in {abs(k+d) for k in lag_set for d in (-1, 0, 1)}:
        knots[j] = Q(2*sum(a[i]*(den-a[i+j]) for i in range(n-j)), n*den**2)
    return {j: (knots[abs(j-1)]+4*knots[j]+knots[j+1])/6 for j in lag_set}


def minimum_projection(prefix_data, sign, lo, hi):
    (mean1, slope1), (mean2, slope2) = prefix_data
    mean, slope = sign*mean2, sign*slope2
    dm, ds = mean1-mean, slope1-slope
    curve = dm*dm+ds*ds/12
    t = max(lo, min(hi, -(mean*dm+slope*ds/12)/curve)) if curve else lo
    return (mean+t*dm)**2+(slope+t*ds)**2/12


def check_mixtures(directory):
    branches = read_cover()
    minimum = None
    total = 0
    for filename, digest, count, _, _ in CASES:
        raw = (directory/filename).read_bytes()
        prior.require(hashlib.sha256(raw).hexdigest() == digest, "changed mixture file")
        data = json.loads(raw)
        prior.require(len(data["half_atoms_z"]) == count and data["n"] == 192, "bad atom set")
        published = [Q(int(v), int(data["weights_den"])) for v in data["weights_num"]]
        prior.require(sum(published) == 1 and min(published) > 0, "bad source weights")
        averaged = [Q(0)]*193
        for row, weight in zip(data["half_atoms_z"], published, strict=True):
            half = list(map(Q, row))
            prior.require(len(half) == 96 and sum(half) == 0 and max(map(abs, half)) <= 1,
                          "atom outside balanced box")
            spin = half + half[::-1]
            prefix = list(accumulate(spin, initial=Q(0)))
            probes = [(segment_average(prefix[k-1], prefix[k]), -spin[k-1]) for k in PREFIXES]
            (mk, sk), (ml, sl) = probes
            norm = abs(mk)+abs(ml)
            slope = (ml*sk-mk*sl)/norm if norm else sk
            prior.require(slope**2/12 <= Q(1, 12), "individual atom failed the physical test")
            tents = tent_lags(spin, range(193))
            slack = {j: v-CAP for j, v in tents.items()}
            for j, v in tents.items():
                averaged[j] += weight*v
            for sign, lo, hi, weights in branches:
                b = minimum_projection(probes, sign, lo, hi)
                bound = b+sum(v*slack[j] for j, v in weights.items())
                minimum = bound if minimum is None else min(minimum, bound)
            total += 1
        prior.require(max(averaged) < CAP, "source mixture exceeds the diagnostic cap")
    prior.require(total == 262 and minimum > Q(11, 125) > Q(1, 12), "direction cut failed")
    print("All", len(branches), "direction intervals passed on all", total, "listed atoms.")
    print("Minimum certified branch expression exceeds 0.088 (offset variance at most 1/12).")


def check_central(directory):
    original = prior.verify(directory)
    peak = Q("0.3806375")
    prior.require(min(row["cert_v4_exact_fr"] for row in original["leaves"][1:]) > peak,
                  "another first-moment interval reaches this cap")
    leaf = json.loads((directory/"cert_global_pure_h_v4.json").read_bytes())["leaves"][0]
    margin, _, _ = prior.minimum_residual(leaf, original["leaves"][0]["cert_exact_fr"],
                                         peak, prior.variance_gain, (Q(9, 100), prior.CAP))
    prior.require(margin > 0 and 500-Q(1, 2)-3*500*Q(9, 100) == Q(729, 2),
                  "central-overlap application failed")
    print("At peak <= 0.3806375 the central tent overlap is < 0.09.")
    print("The squared norm of the 501 mean cut-cell spins must exceed 364.5.")


def check_reconstruction():
    # Half-bin step profiles give three exact phase knots and two affine pieces.
    # Compare the recovered deterministic peak with the relaxed epigraph.
    n, r = 3, 2
    samples = equalities = 0
    for spins in product((Q(-1), Q(0), Q(1)), repeat=n*r):
        if sum(spins):
            continue
        phases = []
        for k in range(r+1):
            colors = []
            for i in range(n+1):
                sl = spins[max(0,r*i-k):min(n*r,r*(i+1)-k)]
                colors.append((sum(((1+v)/2 for v in sl), Q(0))/r,
                               sum(((1-v)/2 for v in sl), Q(0))/r))
            phases.append(colors)

        def mean(values):
            return sum(segment_average(x,y) for x,y in zip(values, values[1:]))/r

        def moment(v, w):
            return sum((2*v[k]*w[k]+v[k]*w[k+1]+v[k+1]*w[k]+2*v[k+1]*w[k+1])/(6*r)
                       for k in range(r))

        A, B = ([[phases[k][i][a] for k in range(r+1)] for i in range(n+1)] for a in (0,1))
        Z = [[x-y for x,y in zip(v,w)] for v,w in zip(A,B)]
        D = [[x+y for x,y in zip(v,w)] for v,w in zip(A,B)]
        s = sum(moment(d,d)-moment(z,z) for z,d in zip(Z,D))/(2*n)
        surplus = sum(mean(z)**2 for z in Z) - (n-Q(1,2)-3*n*s)
        prior.require(surplus >= 0, "fixed-grid norm inequality")
        peak = max(Q(2,n)*sum(moment(A[i], B[i+j]) for i in range(n+1) if 0 <= i+j <= n)
                   for j in range(-n,n+1))
        for m in range(1,n+1):
            def windows(color):
                return [[sum(color[i+h][k] for h in range(m) if 0 <= i+h <= n)
                         for k in range(r+1)] for i in range(1-m,n+1)]
            X, Y = windows(A), windows(B)
            trace = sum(moment(v,v)-mean(v)**2 for v in X+Y)
            prior.require(trace <= Q(n+m,6), "aggregate variance")
            av, bv = [mean(v)/m for v in X], [mean(w)/m for w in Y]
            fixed = [x+(1-x-y)/2 for x,y in zip(av,bv)]
            prior.require(sum(fixed) == Q(n+m,2) and all(0 <= v <= 1 for v in fixed),
                          "reconstruction balance")
            top = max(Q(2,n+m)*sum(v*(1-fixed[i+j]) for i,v in enumerate(fixed)
                                     if 0 <= i+j < n+m) for j in range(-n-m,n+m))
            prior.require(top <= (n*peak+2*m)/(n+m)+trace/((n+m)*m*m), "reconstructed peak")
        samples += 1
    # An even native mesh also realizes the sharp equality for balanced binary steps.
    for native in product((Q(-1),Q(1)),repeat=6):
        if sum(native):
            continue
        knots = (Q(0), *native, Q(0))
        means = [segment_average(x,y) for x,y in zip(knots,knots[1:])]
        s = (6-Q(1,3)-sum(segment_square(x,y) for x,y in zip(knots,knots[1:])))/12
        prior.require(dot(means,means) == 6-Q(1,2)-18*s, "binary equality")
        equalities += 1
    prior.require(samples == 141 and equalities == 20, "test population changed")
    print("Checked 141 balanced profiles at all three window lengths and 20 sharp binary cases.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p84_data", type=Path)
    parser.add_argument("samar_v4", type=Path)
    args = parser.parse_args()
    check_reconstruction()
    check_mixtures(args.p84_data)
    check_central(args.samar_v4.resolve())
