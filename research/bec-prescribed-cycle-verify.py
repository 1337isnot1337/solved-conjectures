"""Check modular path sums and cycle clauses for prescribed BEC palettes.

Run with Python 3.12+:
    python3 research/bec-prescribed-cycle-verify.py

This is a local arithmetic check, not a substitute for the written proof.
"""

from itertools import permutations, product

Q = range(4)
K = (0, 2)


def verify_short_paths():
    assert {
        (a + b + c) % 4 for a, b, c in product(K, repeat=3)
    } == {0, 2}
    assert {(a + b) % 4 for a, b in product((0, 1), (1, 2))} == {1, 2, 3}
    for phase in product(range(2), repeat=3):
        labels_exist = any(
            tuple(x % 2 for x in labels) == phase for labels in permutations(Q, 3)
        )
        assert labels_exist == (len(set(phase)) > 1)


def verify_cycles():
    cases = 0
    for n in range(3, 6):
        for missing in product(Q, repeat=n):
            for phase in product(range(2), repeat=n):
                allowed = [
                    [
                        r for r in Q
                        if r != missing[j]
                        and r % 2 == (phase[(j + 1) % n] - phase[j]) % 2
                    ]
                    for j in range(n)
                ]
                # Along an oriented cycle, selected differences must sum to zero.
                lifts = any(sum(d) % 4 == 0 for d in product(*allowed))
                has_clause = sum(missing) % 2 == 0 and (
                    sum(m + 2 for m in missing) % 4 != 0
                )
                offsets = [sum(missing[:j]) % 2 for j in range(n)]
                corrected_phase = {v ^ o for v, o in zip(phase, offsets)}
                assert lifts == (not has_clause or len(corrected_phase) > 1)
                cases += 1
    return cases


if __name__ == "__main__":
    verify_short_paths()
    count = verify_cycles()
    assert count == 37_376
    print(f"Checked both path sums, eight triangle parity states, and {count} cycles.")
