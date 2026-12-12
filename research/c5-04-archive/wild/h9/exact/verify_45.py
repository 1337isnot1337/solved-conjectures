#!/usr/bin/env python3
"""Prove a uniform positive density of passing partitions at order 45."""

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
from pairs import K, N, PAIRS, obstruction

TOP = 24
T = (N-TOP)//3
SCALE = 10**12
HERE = Path(__file__).resolve().parent
REVISION = "94729409d8ef452d4998e4e6e83ae3c95839bf37"


def prepare(repo, work):
    archive = subprocess.check_output(["git", "-C", repo, "archive", REVISION, "cases"])
    subprocess.run(["tar", "-xf", "-", "-C", work], input=archive, check=True)
    sys.path.insert(0, str(work/"cases/two-triple-cuts"))


def avoid(m):
    pairs = max(0, m*(m-1)-88*3*m+N*22*66)
    p1 = F(T, comb(N, 3))
    p2 = p1*F(T-1, comb(N-3, 3))
    return 1-p1*m+p2*pairs/2*(1-F((T-2)*m, 3*comb(N-6, 3)))


def after_six(m):
    v = max(0, m-366)
    p1 = F(T-2, comb(N-6, 3))
    p2 = p1*F(T-3, comb(N-9, 3))
    return 1-p1*v+p2*comb(v, 2)


def lower(m):
    incidences = 99*m-19*PAIRS
    splits = 10*N*comb(K, 3)-(incidences+1)//2
    short = F(splits*T*(T-1), comb(N, 3)*comb(N-3, 3))*after_six(m)
    long = sum(F(N*comb(T, j)*comb(K, 3*j//2), comb(N, 3*j)) for j in range(3, T+1))
    return avoid(m)-short-long


def verify(repo):
    with TemporaryDirectory() as tmp:
        prepare(repo, Path(tmp))
        with gzip.open(HERE/"prices24.json.gz") as file:
            prices = json.load(file)
        residual, forms = certificate(N, TOP, prices)
        slope = forms.pop(("success",))
        assert slope > 0
        upper, types, maxima = obstruction(forms, residual)
        print(f"{len(prices['equal'])} identities, {len(prices['upper'])} inequalities,"
              f" {len(prices['squares'])} Gram matrices")
        print(f"Coefficient of success = {slope}, residual cost <= "
              f"{ceil(SCALE*residual*N**2)} in units of 10^-12")
        print(f"Checked {types} rooted cycle types.")
        for square, (value, cycles) in sorted(maxima.items()):
            print(f"Root square {square}: {cycles}, cost <= {ceil(SCALE*value)}")
        gaps = []
        for m in range(PAIRS//3, PAIRS+1):
            lo = floor(SCALE*lower(m))
            hi = ceil(SCALE*upper[m])
            gaps.append((lo-hi, m, lo, hi))
        gap, m, lo, hi = min(gaps)
        print(f"Checked {len(gaps)} counts. Minimum at m={m}")
        print(f"{lo} - {hi} = {gap} in units of 10^-12")
        if 20000*gap <= SCALE*slope:
            raise ValueError("insufficient margin for the probability claim")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run Python with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path, help="NOELOO6/wild-number Git checkout")
    verify(parser.parse_args().repo.resolve())

