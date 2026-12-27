"""Controls for rup.cpp.  Usage: python3 test_rup.py [--seed S] [--formulas N] ./rup [FORMULA.cnf PROOF.drup]

Exit status of the checker: 0 verified, 1 not verified, 2 malformed input.
"""
import argparse, itertools, os, pathlib, random, re, subprocess, tempfile

A = argparse.ArgumentParser()
A.add_argument("rup")
A.add_argument("files", nargs="*")
A.add_argument("--seed", type=int, default=1)
A.add_argument("--formulas", type=int, default=1000)
A = A.parse_args()
assert len(A.files) in (0, 2)
RUP = str(pathlib.Path(A.rup).resolve())
TMP = tempfile.TemporaryDirectory(dir="/dev/shm" if os.access("/dev/shm", os.W_OK) else None)  # thousands of small writes
F, P = pathlib.Path(TMP.name, "f.cnf"), pathlib.Path(TMP.name, "p.drup")


def run(formula, proof):
    F.write_text(formula)
    P.write_text(proof)
    return status(F, P)


OUT = ""


def status(f, p):
    global OUT
    r = subprocess.run([RUP, str(f), str(p)], capture_output=True, text=True)
    assert (r.returncode == 0) == r.stdout.startswith("VERIFIED"), r
    OUT = r.stdout
    return r.returncode


UNSAT = "p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n"
CASES = [
    # malformed formulas; every one must be refused even with an empty proof
    ("blank line for a clause", "p cnf 1 1\n\n", "", 2),
    ("blank line, then a clause", "p cnf 1 2\n\n1 0\n", "", 2),
    ("text line", "p cnf 1 1\nhello\n", "", 2),
    ("text after a literal", "p cnf 1 1\n1 x 0\n", "", 2),
    ("decimal", "p cnf 1 1\n1.0 0\n", "", 2),
    ("literal joined to a letter", "p cnf 1 1\n1a 0\n", "", 2),
    ("minus zero", "p cnf 1 1\n-0\n", "", 2),
    ("missing terminator", "p cnf 1 1\n1\n", "", 2),
    ("missing last terminator", "p cnf 1 2\n1 0\n-1\n", "", 2),
    ("empty file", "", "", 2),
    ("no header", "1 0\n", "", 2),
    ("clause before the header", "1 0\np cnf 1 1\n", "", 2),
    ("two headers", "p cnf 1 1\np cnf 1 1\n1 0\n", "", 2),
    ("header without counts", "p cnf\n1 0\n", "", 2),
    ("header with one count", "p cnf 1\n1 0\n", "", 2),
    ("header with three counts", "p cnf 1 1 1\n1 0\n", "", 2),
    ("header with a word", "p cnf 1 one\n1 0\n", "", 2),
    ("header of another kind", "p sat 1 1\n1 0\n", "", 2),
    ("negative counts", "p cnf -1 -1\n", "", 2),
    ("too few clauses", "p cnf 1 2\n1 0\n", "", 2),
    ("too many clauses", "p cnf 1 1\n1 0\n-1 0\n", "", 2),
    ("literal too large", "p cnf 1 1\n2 0\n", "", 2),
    ("literal too small", "p cnf 1 1\n-2 0\n", "", 2),
    ("literal beyond 64 bits", "p cnf 1 1\n99999999999999999999 0\n", "", 2),
    ("end marker", "p cnf 1 1\n1 0\n%\n0\n", "", 2),
    # malformed proofs of an unsatisfiable formula
    ("proof with a text line", UNSAT, "1 0\nhello\n0\n", 2),
    ("proof with text after the end", UNSAT, "1 0\n0\nhello\n", 2),
    ("proof without a terminator", UNSAT, "1\n", 2),
    ("proof with a large literal", UNSAT, "3 0\n1 0\n0\n", 2),
    ("proof with a header", UNSAT, "p cnf 2 4\n1 0\n0\n", 2),
    ("proof with a late deletion mark", UNSAT, "1 d 0\n", 2),
    ("proof with an unfinished deletion", UNSAT, "1 0\nd 1 2\n", 2),
    # well-formed inputs that are not refutations
    ("satisfiable formula, empty proof", "p cnf 1 1\n1 0\n", "", 1),
    ("satisfiable formula, blank proof", "p cnf 1 1\n1 0\n", "\n\n", 1),
    ("satisfiable formula, false empty clause", "p cnf 1 1\n1 0\n", "0\n", 1),
    ("no clauses", "p cnf 0 0\n", "0\n", 1),
    ("false step", "p cnf 2 1\n1 2 0\n", "1 0\n", 1),
    ("empty proof", UNSAT, "", 1),
    ("empty clause claimed at once", UNSAT, "0\n", 1),
    ("clause used after deletion", UNSAT, "d 1 2 0\n1 0\n0\n", 1),
    # well-formed refutations
    ("genuine empty clause", "p cnf 1 1\n0\n", "", 0),
    ("genuine empty clause after another", "p cnf 1 2\n1 0\n0\n", "", 0),
    ("contradicting units", "p cnf 1 2\n1 0\n-1 0\n", "", 0),
    ("two steps", UNSAT, "1 0\n0\n", 0),
    ("comments, blanks, tabs, returns", "c x 1 0\n\n p  cnf\t2 4 \r\n1 2 0 1 -2 0\nc 5 0\n\n-1\n\n2 0\n  -1 -2 0\r\n\n", "c y\n\n 1\n0 0\n", 0),
    ("deletion after use", UNSAT, "1 0\nd 1 2 0\n0\n", 0),
]


def clauses(cs):
    return "".join(" ".join(map(str, c + [0])) + "\n" for c in cs)


def models(n, cs):
    return [a for a in itertools.product((False, True), repeat=n) if all(any((l > 0) == a[abs(l) - 1] for l in c) for c in cs)]


def tree_proof(n):
    """Clauses excluding every partial assignment, longest first: a refutation exactly when the formula is unsatisfiable."""
    return [[-s * v for v, s in enumerate(signs, 1)] for k in range(n, -1, -1) for signs in itertools.product((1, -1), repeat=k)]


def main():
    wrong = [(name, want, got) for name, f, p, want in CASES if (got := run(f, p)) != want]
    assert not wrong, wrong
    print(len(CASES), "fixed cases pass")
    for args in ((F, "/nonexistent"), ("/nonexistent", P), (TMP.name, P), (F, TMP.name)):
        assert status(*args) == 2, args
    assert subprocess.run([RUP], capture_output=True).returncode == 2
    print("unreadable files and wrong usage are refused")

    rng, count = random.Random(A.seed), dict.fromkeys(("satisfiable", "unsatisfiable", "refuted without a step", "accepted random steps"), 0)
    for _ in range(A.formulas):
        n = rng.randint(2, 4)
        size = lambda: rng.choice((2, 2, 3, 3, 3, 3, 3, 1)) if rng.random() < 0.6 else 3
        clause = lambda: [rng.choice((1, -1)) * v for v in (rng.sample(range(1, n + 1), min(n, size())) if rng.random() < 0.9 else rng.choices(range(1, n + 1), k=3))]
        cs = [clause() for _ in range(rng.randint(2 * n, 7 * n))]
        text, sat = f"p cnf {n} {len(cs)}\n" + clauses(cs), models(n, cs)
        count["satisfiable" if sat else "unsatisfiable"] += 1
        # a complete proof is verified exactly when the formula is unsatisfiable
        assert run(text, clauses(tree_proof(n))) == (1 if sat else 0), text
        count["refuted without a step"] += " 0 proof steps" in OUT
        # every accepted step is implied by the formula
        steps = [(rng.random() < 0.3, rng.choice(cs) if rng.random() < 0.4 else clause()) for _ in range(8)]
        got = run(text, "".join(("d " if d else "") + clauses([c]) for d, c in steps))
        assert got in (0, 1) and not (sat and got == 0), (text, steps)
        number = int(re.search(r"\d+", OUT)[0]) - ("NOT implied" in OUT)
        for c in [c for d, c in steps if not d][:number]:
            assert all(any((l > 0) == a[abs(l) - 1] for l in c) for a in sat), (text, steps, c)
        count["accepted random steps"] += number
    print(f"{A.formulas} random formulas (seed {A.seed}) agree with truth tables: {count}")

    if A.files:
        f, p = (pathlib.Path(x).read_text() for x in A.files)
        lines = p.splitlines(keepends=True)
        head, body = f.split("\n", 1)
        first, rest = body.split("\n", 1)
        middle = len(lines) // 2
        assert run(f, p) == 0
        print(OUT.strip())
        assert run(f, p + "\n\nc end\n") == 0
        for name, want, formula, proof in (
            ("truncated proof", 1, f, "".join(lines[: len(lines) // 50])),
            ("false step", 1, f, "1 0\n" + p),
            ("text line in the proof", 2, f, "".join(lines[:middle]) + "x\n" + "".join(lines[middle:])),
            ("unfinished last record", 2, f, p + "1\n"),
            ("clause replaced by a blank line", 2, head + "\n\n" + rest, p),
            ("clause without a terminator", 2, f.rstrip().rsplit(" ", 1)[0] + "\n", p),
            ("clause removed", 2, head + "\n" + rest, p),
        ):
            assert run(formula, proof) == want, name
        print("the given refutation is verified; truncated, false and malformed versions are refused")


main()
