#!/usr/bin/env python3
"""All integer boxes for the K37 seven-point argument, with a pinned dependency."""

import argparse
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from long_components import long_bounds
from obstruction import all_types, obstruction

HERE = Path(__file__).resolve().parent
REVISION = "94729409d8ef452d4998e4e6e83ae3c95839bf37"


def prepare(repo, work):
    archive = subprocess.check_output(["git", "-C", repo, "archive", REVISION, "cases"])
    subprocess.run(["tar", "-xf", "-", "-C", work], input=archive, check=True)
    cases = work/"cases"
    forest = cases/"two-triple-cuts/forest"
    sys.path[:0] = [str(cases/"absorption"), str(forest.parent)]
    tool = [os.environ.get("CXX", "g++"), "-std=c++20", "-O2",
            "-fsanitize=undefined", "-fno-sanitize-recover=all", "-I", forest]
    for name, src in (("avoid", cases/"absorption/avoidance.cpp"), ("short", HERE/"short.cpp")):
        subprocess.run([*tool, src, "-o", work/name], check=True)
    (work/"region-prices.txt").write_bytes((forest/"socket-region-prices.txt").read_bytes())
    tables = {}
    for q in range(7, 38, 3):
        data = subprocess.check_output([work/"avoid", "37", "1", str(q),
                                        "--design", "222", "666", "7"])
        (work/f"root-{q}.txt").write_bytes(data)
        table = []
        for line in data.splitlines():
            v, lo, hi = map(int, line.split())
            if v != len(table):
                raise ValueError("root table index")
            table.append((lo, hi))
        tables[q] = table
    return tables


def verify(repo):
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        tables = prepare(repo, work)
        upper = obstruction()
        long = long_bounds(tables)
        print(f"Checked {len(all_types())} rooted cycle types and {len(long)} component bounds.",
              flush=True)
        rows = subprocess.check_output([work/"short"], cwd=work, text=True).splitlines()
        boxes = 0
        gaps = {}
        for line in rows:
            m, lower, x, count = map(int, line.split())
            if m in gaps or count <= 0 or not 0 <= lower <= 10**12:
                raise ValueError(f"invalid short-component row at {m}")
            boxes += count
            gaps[m] = lower-long[m]-upper[m], m, x, lower, long[m], upper[m]
        if gaps.keys() != set(range(222, 667)):
            raise ValueError("incomplete range")
        gap, m, x, short, missed, obstruction_bound = min(gaps.values())
        print(f"Checked {boxes} boxes over {len(gaps)} values of m.")
        print(f"Minimum at m={m}, X box starting at {x}")
        print(f"{short} - {missed} - {obstruction_bound} = {gap} in units of 10^-12")
        if 3500*gap <= 2*162967*10**7:
            raise ValueError("insufficient margin for the claimed probability")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run Python with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path, help="NOELOO6/wild-number Git checkout")
    verify(parser.parse_args().repo.resolve())
