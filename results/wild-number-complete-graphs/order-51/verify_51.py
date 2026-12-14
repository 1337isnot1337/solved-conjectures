#!/usr/bin/env python3
"""Replay the K51 high-root certificate using the pinned wild-number Git object."""
import argparse
from contextlib import chdir
from fractions import Fraction
import gzip
import json
from math import ceil
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
REVISION = "94729409d8ef452d4998e4e6e83ae3c95839bf37"
UNIT = 10**12


def cover(rows, first=1051, last=1275):
    """Prove that every integer (m, D, X) allowed by the incidence bounds is tested."""
    for a, b, lo, hi, d, e, x, y, upper, lower in rows:
        if not (first <= a <= lo <= hi <= b <= last and
                0 <= d <= e <= 8925 + 3*(1275-lo)//2 and
                0 <= x <= y <= 10*e + 114*hi - 28050 and
                0 <= upper < lower <= 150*UNIT):
            raise ValueError(f"invalid certificate row at {lo}, {d}, {x}")
    for m in range(first, last + 1):
        h = 114*m - 28050
        stop = 8926 + 3*(1275-m)//2
        rectangles = [(d, e, x, y) for _, _, lo, hi, d, e, x, y, *_ in rows if lo <= m <= hi]
        edges = sorted({0, stop} | {z for d, e, _, _ in rectangles for z in (d, e+1) if z < stop})
        for left, right in zip(edges, edges[1:]):
            # Active rectangles are constant, and both X limits increase in D.
            cursor = 10*left + max((h+9)//10, (h-9*left+1)//2)
            through = 10*(right-1) + h
            for x, y in sorted((x, y) for d, e, x, y in rectangles if d <= left <= e):
                if x > cursor:
                    break
                cursor = max(cursor, y+1)
            if cursor <= through:
                raise ValueError(f"gap at m={m}, D in [{left},{right}), X={cursor}")


def build(repo, work):
    # Extract the fixed tree independently of untracked files or local edits.
    archive = subprocess.check_output(["git", "-C", repo, "archive", REVISION, "cases"])
    subprocess.run(["tar", "-xf", "-", "-C", work], input=archive, check=True)
    src = work / "cases/two-triple-cuts/forest"
    sys.path[:0] = [str(src), str(src.parent)]
    for name, source in {
        "avoid": work / "cases/absorption/avoidance.cpp",
        "caps": src / "rooted_socket_bounds.cpp",
        "mass": src / "joint_hub_bounds.cpp",
        "transfer": src / "accumulate_cycle_prices.cpp",
    }.items():
        cmd = [os.environ.get("CXX", "g++"), "-std=c++20", "-O2",
               "-fsanitize=undefined", "-fno-sanitize-recover=all"]
        if name in ("caps", "mass"):
            cmd.append("-DWILD_NUMBER_GROUPED_REGIONS")
        subprocess.run([*cmd, source, "-o", work/name], check=True)
    return src


def prepare(src, work, lo, hi, planes):
    from verify import coefficients, table, upper
    from verify_distinct_sockets import make_tables
    from verify_joint_socket_bands import six_tables

    folders = make_tables(work, work/"avoid", lo, hi)
    six_tables(folders, work/"avoid", lo, hi)
    with gzip.open(src/"short-spectra-prices.json.gz") as stream:
        rules = [json.load(stream)["1275-1275"]["nine"]["rule"]]
    with gzip.open(src/"near-component-prices.json.gz") as stream:
        prior = json.load(stream)["51"]
    mid = (lo+hi)//2
    rules.extend(p["rules"] for j, p in enumerate(prior) if j in (2, 5) or p["lo"] <= mid <= p["hi"])
    for dest, name, h in ((9, "long-bounds", 9), (9, "reverse-bounds", 0),
                          (6, "p6-forward", 6), (6, "p6-reverse", 0)):
        with chdir(folders[h]), (folders[dest]/f"{name}.txt").open("w") as out:
            table.cache_clear()
            upper.cache_clear()
            for i, rule in enumerate(rules):
                # Recompute the intercept and check every price constraint.
                coeff = coefficients(51, lo, hi, rule, planes[f"{name}-{i}"],
                                     hub="forward" if h else "reverse", marks=dest//3)
                print(lo, hi, *coeff, file=out)


def check(work, masks, row):
    from cycle_socket_moment import joint_cost
    from socket_cell_average import conditional_outside_prices
    from socket_price_transfer import different_prices, overlap_credit
    from verify_hamiltonian import elementary

    _, _, lo, hi, d, e, x, y, upper, lower = row

    def query(program, mode, h, threshold=0):
        args = map(str, (work/program, mode, h, lo, hi, d, e, x, y, threshold))
        return subprocess.check_output(list(args), cwd=work/str(h), text=True)

    caps = {}
    for h in (0, 1, 2, 5):
        for line in query("caps", "caps", h).splitlines():
            q, k = map(int, line.split())
            caps[h, q] = Fraction(k, UNIT)

    def cap(h, q):
        return min(caps[h, q], caps[0, q-h])

    counts = {}
    for line in query("caps", "caps-by-count", 5).splitlines():
        q, m, k = map(int, line.split())
        counts.setdefault(q, []).append((m, Fraction(k, UNIT)))
    outside = conditional_outside_prices(lo, cap, counts)
    costs = different_prices(cap, work/"transfer", work/"supports", masks, expected_outside=outside)
    distinct = joint_cost(lo, hi, d, e, cap, costs, overlap_credit(cap), outside)
    price = ceil(UNIT*elementary(cap)) + ceil(UNIT*distinct)
    mass, cells, tests = map(int, query("mass", "joint", 9, price+1).split())
    if price != upper or mass != lower or price >= mass or min(cells, tests) <= 0:
        raise ArithmeticError(f"failed {row}, got {price} and {mass}")
    print(lo, hi, d, e, x, y, mass-price, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path, help="local Git clone of NOELOO6/wild-number")
    parser.add_argument("--band", type=int, help="only replay the band starting at this m")
    args = parser.parse_args()
    rows = [tuple(map(int, line.split())) for line in (HERE/"boxes.txt").read_text().splitlines()]
    cover(rows)
    with gzip.open(HERE/"planes.json.gz") as stream:
        planes = json.load(stream)
    bands = sorted({(a, b) for a, b, *_ in rows if args.band is None or args.band == a})
    if not bands:
        parser.error("unknown band")
    with TemporaryDirectory() as folder:
        work = Path(folder).resolve()
        src = build(args.repo.resolve(), work)
        from socket_price_transfer import support_bank
        masks = support_bank(work/"supports")
        for a, b in bands:
            prepare(src, work, a, b, planes[f"{a}-{b}"])
            for row in rows:
                if row[:2] == (a, b):
                    check(work, masks, row)
    print("Verified bands", bands)


if __name__ == "__main__":
    main()
