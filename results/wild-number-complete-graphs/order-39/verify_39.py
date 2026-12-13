#!/usr/bin/env python3
"""Replay the order-39 certificates with integer and rational arithmetic."""

import argparse
import gzip
import json
import subprocess
import sys
from math import ceil, floor
from pathlib import Path
from tempfile import TemporaryDirectory

from angles import write_tables
from diagonal import diagonal
from offdiagonal import DELTA, RHO, ROOT, read_types, upper

HERE = Path(__file__).resolve().parent
REVISION = "94729409d8ef452d4998e4e6e83ae3c95839bf37"
UNITS = 10**9


def prepare(repo, work):
    source = "cases/two-triple-cuts"
    archive = subprocess.check_output(["git", "-C", repo, "archive", REVISION, source])
    subprocess.run(["tar", "-xf", "-", "-C", work], input=archive, check=True)
    sys.path[:0] = [str(HERE.parent / "subdivision"), str(work / source)]
    return work / source


def compile_cpp(path, dest):
    subprocess.run(
        [
            "g++",
            "-std=c++20",
            "-O3",
            "-fsanitize=signed-integer-overflow,bounds",
            "-fno-sanitize-recover=all",
            path,
            "-o",
            dest,
        ],
        check=True,
    )


def lower(work, source):
    from pairs import cycle_prices

    from nine import lower_bounds
    from receipt import evaluate

    compile_cpp(source / "nine_point_blockers.cpp", work / "cover")
    with (work / "covers").open("w") as out:
        subprocess.run([work / "cover", "--minimal-covers"], stdout=out, check=True)
    assert len((work / "covers").read_text().splitlines()) == 6428
    degrees = lower_bounds(work / "covers")
    with gzip.open(HERE / "inequalities.json.gz") as file:
        certificate = json.load(file)
    error, c, r, fixed = evaluate(certificate, degrees)
    print(
        f"6428 covers, {len(certificate['eq'])} identities, "
        f"{len(certificate['ge'])} inequalities, {len(certificate['sq'])} matrices"
    )
    print(f"Residual cost at most {ceil(39 * UNITS * error)} in units of 10^-9.")
    count, groups = cycle_prices(fixed, 39)
    assert count == 385
    for square, (value, p) in sorted(groups.items()):
        print(f"Root square {square}, extremal type {p}, cost at most {ceil(UNITS * value)}")
    a = groups[False][0]
    return -a, -c, a - groups[True][0] - r


def check_rows(output, types, prices):
    scores = []
    orbits = 0
    assert len(prices) == len(types) == len(set(types)) == 385
    with output.open() as f:
        for p, z, rows in read_types(f, types):
            # A uniform marked exterior triple has the same marginal as
            # the unmarked experiment. Check the directed rounding errors.
            diff = 9139 * z - sum(size * k for _, k, _, size, _ in rows)
            assert 0 <= diff <= 9139 * (2**10 + 2**13)
            key = ",".join(str(t) for t in p)
            scores.append((upper(p, z, rows, prices[key]), p))
            orbits += len(rows)
    assert orbits == 256985
    best, worst = max(scores)
    assert 10000 * best < 26
    print(f"{len(scores)} cycle types, {orbits} triple orbits, maximum at {worst}")
    return best


def estimate(work):
    from cut_transfer import rooted

    with gzip.open(HERE / "prices.json.gz") as file:
        prices = json.load(file)
    a, c, r = diagonal(prices["diagonal"])
    assert all(10**8 * x <= y for x, y in zip((a, c, r), (1527228, 571641, 335532), strict=True))
    types = sorted(rooted(20))
    compile_cpp(HERE / "marked.cpp", work / "marked")
    with (work / "input").open("w") as f:
        write_tables(f)
        for p in types:
            print(len(p), *p, file=f)
    print("Evaluating marked pairs ...", flush=True)
    with (work / "input").open() as src, (work / "output").open("w") as dst:
        subprocess.run([work / "marked"], stdin=src, stdout=dst, check=True)
    bound = check_rows(work / "output", types, prices["pairs"])
    return a + bound, c + DELTA, r + ROOT + RHO


def compare(low, high):
    lo = [floor(UNITS * x) for x in low]
    hi = [ceil(UNITS * x) for x in high]
    gaps = [a - b for a, b in zip(lo, hi, strict=True)]
    print("Constant, delta and rho in units of 10^-9")
    print("Lower bound under no win", lo)
    print("Unconditional upper bound on pass-weighted energy", hi)
    print("Coefficient gaps", gaps)
    assert all(x >= y for x, y in zip(lo, [18240000, 19990000, 8990000], strict=True))
    assert all(x <= y for x, y in zip(hi, [17900000, 19870000, 8960000], strict=True))
    if gaps[0] <= 0 or min(gaps[1:]) < 0:
        raise ValueError("no strict contradiction")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run Python with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path, help="NOELOO6/wild-number Git checkout")
    with TemporaryDirectory() as folder:
        work = Path(folder)
        source = prepare(parser.parse_args().repo.resolve(), work)
        compare(lower(work, source), estimate(work))
