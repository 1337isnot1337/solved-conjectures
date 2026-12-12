#!/usr/bin/env python3
"""Rational certificates for the wild number by successive subdivisions."""

import argparse
from fractions import Fraction as F
import gzip
import json
from math import ceil, comb, floor
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from levels import certificate
from pairs import obstruction

SCALE = 10**12
HERE = Path(__file__).resolve().parent
REVISION = "94729409d8ef452d4998e4e6e83ae3c95839bf37"


def prepare(repo, work):
    archive = subprocess.check_output(["git", "-C", repo, "archive", REVISION, "cases"])
    subprocess.run(["tar", "-xf", "-", "-C", work], input=archive, check=True)
    sys.path.insert(0, str(work/"cases/two-triple-cuts"))


def lower(n, top, m):
    t, k = (n-top)//3, n//2
    p1 = F(t, comb(n, 3))

    def cuts(j):
        return F(n*comb(t, j)*comb(k, 3*j//2), comb(n, 3*j))

    if n != 45:
        return 1-p1*m-sum(cuts(j) for j in range(2, t+1))

    assert t == 7
    p2 = p1*F(t-1, comb(n-3, 3))
    pairs = max(0, m*(m-1)-88*3*m+n*22*66)
    avoid = 1-p1*m+p2*pairs/2*(1-F((t-2)*m, 3*comb(n-6, 3)))
    v = max(0, m-366)
    q1 = F(t-2, comb(n-6, 3))
    q2 = q1*F(t-3, comb(n-9, 3))
    after_six = 1-q1*v+q2*comb(v, 2)
    incidences = 99*m-19*comb(n, 2)
    splits = 10*n*comb(k, 3)-(incidences+1)//2
    return avoid-p2*splits*after_six-sum(cuts(j) for j in range(3, t+1))


def verify(n, top, denominator):
    with gzip.open(HERE/f"prices{n}.json.gz") as file:
        prices = json.load(file)
    residual, forms = certificate(n, top, prices)
    slope = forms.pop(("success",))
    assert slope > 0
    upper, types, maxima = obstruction(forms, residual, n)
    print(f"Order {n}, level {top}. {len(prices['equal'])} identities,"
          f" {len(prices['upper'])} inequalities, {len(prices['squares'])} Gram matrices")
    print(f"Coefficient of success = {slope}, residual cost <= "
          f"{ceil(SCALE*residual*n**2)} in units of 10^-12")
    print(f"Checked {types} rooted cycle types.")
    for square, (value, cycles) in sorted(maxima.items()):
        print(f"Root square {square}: {cycles}, cost <= {ceil(SCALE*value)}")
    gaps = []
    pairs = comb(n, 2)
    for m in range(pairs//3, pairs+1):
        lo = floor(SCALE*lower(n, top, m))
        hi = ceil(SCALE*upper[m])
        gaps.append((lo-hi, m, lo, hi))
    gap, m, lo, hi = min(gaps)
    print(f"Checked {len(gaps)} counts. Minimum at m={m}")
    print(f"{lo} - {hi} = {gap} in units of 10^-12")
    print("density",float(gap/SCALE/slope),float(slope));
    if gap<=0:
        raise ValueError("insufficient margin for the probability claim")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run Python with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path, help="NOELOO6/wild-number Git checkout")
    with TemporaryDirectory() as tmp:
        prepare(parser.parse_args().repo.resolve(), Path(tmp))
        for case in [(19, 16, 1000000), (25, 19, 1000000), (31, 19, 1000000), (45, 24, 20000)]:
            verify(*case)
