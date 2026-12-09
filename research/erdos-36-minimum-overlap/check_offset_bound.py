#!/usr/bin/env python3
"""Replay a fixed rational lower bound for unrestricted Erdős minimum overlap."""

import argparse
import hashlib
import json
import sys
from fractions import Fraction as F
from pathlib import Path


TARGET = F("0.380635951008")
CAP = F("0.381")
BESSEL_LOWER = F("0.40528")
SOURCE = {
    "cert_global_pure_h_v4.json": "b76420db6fd15f0bc1438e33031f2783c8d3205499fb5f9971841c44caa0c30c",
    "verify_lower_pure_h_v3.py": "9b2a6bd6463002530dfa675628f3bfe996a83dc9bdc6e1a7b09abe919ed1660c",
    "verify_lower_pure_h_v4.py": "3bd0839153022b12e1fdb754b5f17c1edf9351814868770a01f272b27a0e1666",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def variance_gain(s, n):
    # Both endpoints bound the wrapped deficit. The quadratic is concave.
    def gain(d):
        return (BESSEL_LOWER * d - d**2 / 3) / n**2

    return min(gain(2*s), gain(2*s + F(2, 3*n)))


def minimum_residual(leaf, base, target, gain, interval=(F(0), CAP)):
    n = leaf["n"]
    mu = [F(x) for x in leaf["mu"]]
    lam = [F(x) for x in leaf["lam"]]
    alpha = F(leaf["alpha"])
    theta = F(leaf["v4_subadd"]["theta"])
    require(len(mu) == 2*n + 1 and len(lam) == n + 1, "dimension mismatch")
    require(alpha >= 0 and min(lam) >= 0 and theta >= 0, "invalid multiplier")
    positive_mass = sum(max(0, v) * (F(1, 2) if i in (0, 2*n) else 1)
                        for i, v in enumerate(mu))
    penalty = sum(max(0, theta - v) * (F(1, 3) if i in (0, n) else 1)
                  for i, v in enumerate(lam))
    pairs = {j: max(0, min(mu[n-j], mu[n+j])) for j in range(1, 10)}
    require(n > 9 and positive_mass >= 2*sum(pairs.values()), "lag budget")
    require(0 < target < CAP and 2*CAP + F(2, 3*n) <= 1, "invalid parameter range")

    def residual(s):
        diagonal = 2*n*theta*s - penalty
        lag_slack = max(0, -mu[n])*s + sum(
            w * max(0, 2*target - 6*j*s) for j, w in pairs.items())
        return positive_mass*(base - target) + (alpha*gain(s, n) + diagonal)/4 + lag_slack

    left, right = interval
    require(0 <= left < right <= CAP, "invalid central-overlap interval")
    knots = {left, right}
    knots.update(target/(3*j) for j in pairs if left < target/(3*j) < right)
    margin, point = min((residual(s), s) for s in knots)
    return margin, point, len(knots)


def verify(directory):
    for filename, digest in SOURCE.items():
        contents = (directory / filename).read_bytes()
        require(hashlib.sha256(contents).hexdigest() == digest, f"source hash mismatch: {filename}")

    sys.path.insert(0, str(directory))
    import verify_lower_pure_h_v4 as source

    data = json.loads((directory / "cert_global_pure_h_v4.json").read_bytes())
    original = source.verify_global_v4(data)
    require(original["global_floor25"] == "0.3806359418554163650082545", "source floor changed")
    require(original["num_leaves"] == 19 and original["bottleneck_idx"] == 0, "wrong cover")
    require(all(r["cert_v4_exact_fr"] > TARGET for r in original["leaves"][1:]),
            "another parameter interval needs refinement")
    pi_upper = source.v3.compute_certified_pi_bounds()[1]
    require(BESSEL_LOWER < 4/pi_upper**2, "incorrect rational Bessel lower bound")

    leaf = data["leaves"][0]
    base = original["leaves"][0]["cert_exact_fr"]
    require(leaf["n"] == 500 and F(leaf["v4_subadd"]["U_cap"]) == CAP, "wrong leaf")
    margin, point, count = minimum_residual(leaf, base, TARGET, variance_gain)
    require(count == 11 and margin > 0, "new endpoint certificate failed")
    require(point == TARGET/27, "unexpected limiting central overlap")

    next_cap = F("0.380636")
    require(all(r["cert_v4_exact_fr"] > next_cap for r in original["leaves"][1:]),
            "another leaf can reach the inverse-theorem cap")
    outside = ((F(0), F(7, 500)), (F(7, 200), CAP))
    for interval in outside:
        low, location, size = minimum_residual(leaf, base, next_cap, variance_gain, interval)
        require(low > 0, "inverse central-overlap exclusion failed")
        print("Excluded S_0 interval", interval, "at", size, "knots. Least residual >=",
              source.v3.frac_floor_decimal_str(low, 16), "at", location)

    # Distinguish the new variance recovery from the one in the source.
    def original_gain(s, n):
        q0 = 1 - 2*CAP - F(2, 3*n)
        return F(2, 5*n*n) * q0/(2 + q0) * F(4, 3*n)

    require(minimum_residual(leaf, base, TARGET, original_gain)[0] < 0,
            "old gain unexpectedly certifies this target")
    require(minimum_residual(leaf, base, F("0.380635952"), variance_gain)[0] < 0,
            "inflated target unexpectedly passes")
    print("Replayed all 19 source intervals. Source floor:", original["global_floor25"])
    print("18 other intervals exceed the target. The refined interval passed", count, "knots.")
    print("Smallest residual >=", source.v3.frac_floor_decimal_str(margin, 16), "at S_0 =", point)
    print("Both rejection controls passed. Unrestricted lower bound: 0.380635951008")
    return original


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help="pinned c1b_lower_v4_joint directory")
    verify(parser.parse_args().upstream.resolve())
