"""Replay the ordered unit-propagation proofs for the four-connector banks.

The caller supplies the exact native clauses at their original one-based IDs.
The files store a sorted clause and ordered parent IDs for each learned clause.
Learned IDs are consecutive after the original DIMACS clause count.
"""

import argparse
from functools import lru_cache
import lzma
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unsigned(stream):
    """Decode one unsigned base-128 integer, least significant group first."""
    n = 0
    for shift in range(0, 63, 7):
        byte = next(stream)
        n |= (byte & 127) << shift
        if byte < 128:
            return n
    raise ValueError("Invalid proof integer")


@lru_cache(maxsize=2)
def load_case(case):
    require(case in {"two", "three"}, "Unknown four-connector case")
    path = Path(__file__).with_name(f"four_connector_{case}_support.rup.xz")
    data = lzma.decompress(path.read_bytes())
    require(data.startswith(b"4RUP1"), "Invalid proof format")
    run = iter(data[5:])
    variables, originals, count = unsigned(run), unsigned(run), unsigned(run)
    ids = []
    last = 0
    for _ in range(count):
        next_id = last + unsigned(run)
        require(last < next_id <= originals, "Invalid input clause ID")
        ids.append(next_id)
        last = next_id
    learned, literal_length = unsigned(run), unsigned(run)
    body = bytes(run)
    require(literal_length <= len(body), "Missing literal data")
    return (variables, originals, tuple(ids), learned,
            body[:literal_length], body[literal_length:])


def required_inputs(case):
    """Return the original one-based DIMACS IDs required from the bank."""
    return load_case(case)[2]


def verify_case(case, input_clauses):
    """Require an empty-clause derivation and return (lemmas, propagation steps)."""
    variables, originals, ids, learned, lit_data, hint_data = load_case(case)
    db = {}
    for idx in ids:
        clause = tuple(input_clauses[idx])
        require(all(type(v) is int and 0 < abs(v) <= variables for v in clause),
                f"Invalid literal in native clause {idx}")
        db[idx] = clause
    lits, hints = iter(lit_data), iter(hint_data)
    steps = 0
    for idx in range(originals + 1, originals + learned + 1):
        code = 0
        clause = []
        for _ in range(unsigned(lits)):
            code += unsigned(lits)
            var = 1 + (code >> 1)
            require(var <= variables, "Invalid learned literal")
            clause.append(-var if code & 1 else var)
        # Start from the negation of the new clause. For each parent, all
        # literals except at most one must already be false.
        false = set(clause)
        conflict = any(-v in false for v in clause)
        parent = idx
        for _ in range(unsigned(hints)):
            n = unsigned(hints)
            parent += -(1 + (n >> 1)) if n & 1 else n >> 1
            reason = db[parent]
            require(not conflict, "Hints after unit-propagation conflict")
            unit = None
            for v in reason:
                if v not in false:
                    require(unit is None or v == unit, f"Nonunit reason {parent}")
                    unit = v
            if unit is None:
                conflict = True
            else:
                require(-unit not in false, f"Satisfied reason {parent}")
                false.add(-unit)
            steps += 1
        require(conflict, f"No conflict in proof of clause {idx}")
        db[idx] = tuple(clause)
    require(learned and not db[originals + learned], "No final empty clause")
    require(next(lits, None) is None and next(hints, None) is None,
            "Trailing proof data")
    return learned, steps


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=("two", "three"))
    parser.add_argument("dimacs", type=Path)
    args = parser.parse_args()
    rows = {}
    for line in args.dimacs.read_text().splitlines():
        if not line or line.startswith(("p ", "c")):
            continue
        values = [int(token) for token in line.split()]
        require(values[-1] == 0, "Unterminated DIMACS clause")
        rows[len(rows) + 1] = values[:-1]
    lemmas, steps = verify_case(args.case, rows)
    print(f"Empty clause verified by {lemmas} lemmas and {steps} propagation steps.")


if __name__ == "__main__":
    main()
