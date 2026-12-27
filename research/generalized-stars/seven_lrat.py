"""Generate binary LRAT refutations for the seven-coordinate ordering checks.

Run seven_order.py --products-only separately for the numerical comparisons.
Requires Lean 4.35.0 with its bundled CaDiCaL and no Python packages.
"""

import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import seven_order as model


def build(directory):
    source = Path(__file__).resolve().with_name("SevenLRAT.lean")
    root = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    tools = Path(root) / "bin"
    code = directory / "SevenLRAT.c"
    checker = directory / "SevenLRAT"
    subprocess.run([tools / "lean", "-j1", "-DwarningAsError=true", "-c", code, source.name],
                   cwd=source.parent, check=True)
    subprocess.run([tools / "leanc", "-O2", "-o", checker, code], check=True)
    return checker, tools / "cadical"


def replay(key, checker, solver):
    active = tuple(map(int, key))
    words = model.constructions(active) + [model.parse(w) for w in model.EXTRA.get(key, "").split()]
    if key in ("12345", "123456"):
        cnf, orders = model.reverse_clauses(active, words)
    else:
        cnf, orders = model.clauses(active, words, rank=7, greedy=True)
    variables = max(abs(x) for clause in cnf for x in clause)
    count = len(cnf)
    with TemporaryDirectory() as tmp:
        formula = Path(tmp) / "formula.cnf"
        proof = Path(tmp) / "proof.lrat"
        with formula.open("wb") as out:
            out.write(f"p cnf {variables} {count}\n".encode("ascii"))
            for clause in cnf:
                if not clause or 0 in clause:
                    raise ValueError("invalid clause")
                out.write((" ".join(map(str, clause)) + " 0\n").encode("ascii"))
        print(key, orders, "orders", count, "clauses", flush=True)
        del cnf
        status = subprocess.run([solver, "-q", "--lrat", "--binary", formula, proof])
        if status.returncode != 20:
            raise RuntimeError(f"CaDiCaL failed on {key} with exit {status.returncode}")
        subprocess.run([checker, formula, proof], check=True)
    return orders, count


def main():
    keys = ["".join(map(str, levels)) for levels in model.cases()]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", nargs="+", choices=keys, metavar="LEVELS")
    args = parser.parse_args()
    if args.only:
        keys = [key for key in keys if key in args.only]
    total_orders = total_clauses = 0
    with TemporaryDirectory() as tmp:
        checker, solver = build(Path(tmp).resolve())
        for key in keys:
            orders, count = replay(key, checker, solver)
            total_orders += orders
            total_clauses += count
    print(f"Verified {len(keys)} LRAT refutations for {total_orders} orders and {total_clauses} clauses")


if __name__ == "__main__":
    main()
