#!/usr/bin/env python3
"""Check the two lower bounds for winning partitions at orders 33 and 34."""

import argparse
import gzip
import json
import subprocess
import sys
from fractions import Fraction as F
from math import ceil, floor
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
REVISION = "94729409d8ef452d4998e4e6e83ae3c95839bf37"
SOURCE = "cases/two-triple-cuts"


def blockers(repo, work):
    """Use only the pinned blocker enumerator and its decoder, as at order 39."""
    tree = subprocess.check_output(["git", "-C", repo, "archive", REVISION, SOURCE])
    subprocess.run(["tar", "-xf", "-", "-C", work], input=tree, check=True)
    source = work / SOURCE
    sys.path.extend([str(HERE.parent / "subdivision"), str(source)])
    subprocess.run(
        [
            "g++",
            "-std=c++20",
            "-O3",
            "-fsanitize=signed-integer-overflow,bounds",
            "-fno-sanitize-recover=all",
            source / "nine_point_blockers.cpp",
            "-o",
            work / "enumerate",
        ],
        check=True,
    )
    covers = work / "covers"
    with covers.open("w") as out:
        subprocess.run([work / "enumerate", "--minimal-covers"], stdout=out, check=True)
    assert len(covers.read_text().splitlines()) == 6428
    return covers


def compare(error, c, r, w, fixed):
    from cycles import prices

    # The histogram identity is n_2 / 528 = 3 delta - 2 rho.
    # Pay for any positive remainder using delta <= 2/3.
    alpha = F(45, 1000)
    correction = max(0, c + 1 + 3 * alpha) * F(2, 3)
    by_type = prices(fixed)
    assert 528 * w <= 137281
    print(f"Rooted cycle types {len(by_type)}, residual allowance <= {ceil(10**9*33*error)} / 10^9")
    print("Multiplier on the win probability at most", ceil(528 * w))

    # Each value, multiplied by 10,000, is bounded using integers.
    for name, charge, target in (
        ("Pairs with seven squares", lambda p: F(316, 10000) * (p.count(2) == 7), 3213300),
        ("All squares", lambda p: F(165, 10000) * p.count(2), 3655500),
    ):

        def cost(p):
            return by_type[p] + (r - 2 * alpha) * (p[0] == 2) - charge(p)

        worst = max(by_type, key=cost)
        rhs = 528 * (1 - correction - cost(worst))
        assert 10000 * rhs >= target
        print(f"{name}, worst type {worst}, lower bound {floor(10000*rhs)} / 10000")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for the exact checks.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path, help="NOELOO6/wild-number Git checkout")
    repo = parser.parse_args().repo.resolve()
    with TemporaryDirectory() as folder:
        covers = blockers(repo, Path(folder))
        from nine import lower_bounds
        from receipt import evaluate

        with gzip.open(HERE / "bounds.json.gz") as src:
            certificate = json.load(src)
        print(
            f"6428 covers, {len(certificate['eq'])} equalities, "
            f"{len(certificate['ge'])} inequalities, {len(certificate['sq'])} matrices"
        )
        compare(*evaluate(certificate, lower_bounds(covers)))


if __name__ == "__main__":
    main()
