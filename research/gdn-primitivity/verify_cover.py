"""Replay all graph exclusions and check coverage by reverse unit propagation."""
import argparse
from collections import Counter
from pathlib import Path
import shutil
import subprocess
import tempfile

from cover import candidate, obstruction, outside

ROOT = Path(__file__).resolve().parent
ORDERS = (10, 11, 12, 13, 14, 15)


def checked_formula(n):
    f, edges, _ = candidate(n)
    counts = Counter()
    for line in (ROOT / f"{n}.cuts").read_text().splitlines():
        x = int(line, 16)
        if not 0 <= x < 1 << (n*n):
            raise ValueError("oversized graph")
        rows = [(x >> (n*i)) & ((1 << n)-1) for i in range(n)]
        reason = obstruction(rows)
        if reason is None:
            raise ValueError(f"unjustified exclusion at order {n}: {line}")
        counts[reason] += 1
        f.add(*outside(edges, rows))
    print(n, f.nvar, len(f.clauses), dict(counts), flush=True)
    return f


def produce(f, path):
    """Only the proof proposal uses a solver."""
    from pysat.solvers import Glucose4

    with Glucose4(bootstrap_with=f.clauses, with_proof=True) as s:
        if s.solve() is not False:
            raise ValueError("no contradiction returned")
        with path.open("w") as out:
            for line in s.get_proof():
                if not line.startswith("d"):
                    print(line, file=out)


def verify(args, tmp):
    checker = tmp / "rup"
    if not args.cuts_only:
        subprocess.run(["g++", "-std=c++17", "-O2", "-Wall", "-Wextra",
                        ROOT / "rup.cpp", "-o", checker], check=True)
        # Reject a false learned unit, accept a refutation by failed literals.
        bad = b"2 1\n1 2 0\n1 0\n0\n"
        good = b"2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n1 0\n0\n"
        for instance, expected in ((good, 0), (bad, 1)):
            result = subprocess.run([checker], input=instance, capture_output=True)
            if result.returncode != expected:
                raise RuntimeError("RUP checker self-test failed")

    for n in args.orders or ORDERS:
        f = checked_formula(n)
        if args.cuts_only:
            continue
        # Write the base formula before asking for any proof clauses.
        formula = tmp / "input"
        with formula.open("w") as out:
            print(f.nvar, len(f.clauses), file=out)
            for clause in f.clauses:
                print(*clause, 0, file=out)
        proof = (args.replay or args.save or tmp) / f"{n}.rup"
        if not args.replay:
            produce(f, proof)
        with formula.open("ab") as out, proof.open("rb") as source:
            shutil.copyfileobj(source, out)
        with formula.open("rb") as data:
            subprocess.run([checker], stdin=data, check=True)
    print("Graph exclusions checked." if args.cuts_only else "All requested covers checked.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("orders", nargs="*", type=int, help="default is all orders")
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--save", type=Path, help="keep proofs in this existing directory")
    mode.add_argument("--replay", type=Path, help="use existing proofs, without a solver")
    mode.add_argument("--cuts-only", action="store_true", help="omit the coverage proof")
    with tempfile.TemporaryDirectory() as directory:
        verify(p.parse_args(), Path(directory))
