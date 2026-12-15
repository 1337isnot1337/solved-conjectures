# Computational handoff for Erdős #271

Worker 43 stopped on 2 December 2026. The full conjecture, including the growth of the two-term seed {0, 4}, remains unresolved.

## Result for fixed-width ternary shells

Every finite-seed Stanley sequence satisfying the [shell hypothesis](../shell-dynamics.md) at some width from 2 through 94 has Type 1 growth. The hypothesis allows an arbitrary finite beginning and arbitrarily many shell phases. This is a finite classification of one proposed counterexample mechanism.

The shell theorem forces every recurrent mask to be a translate of a normalized modular set, and its cardinality is the only quantity needed for the growth test. The exhaustive enumeration found at most one cardinality at every width through 94 except the following four. Each row gives the numbers of normalized masks of the indicated sizes and the numbers of possible transitions after applying necessary conditions. Translates that fit in the row are included in the transition counts.

| Width | Normalized masks by size | Smaller to larger | Larger to smaller |
| --- | --- | ---: | ---: |
| 83 | 1 of size 15, 37 of size 16 | 0 | 2 |
| 84 | 2 of size 15, 473 of size 16 | 8 | 0 |
| 86 | 2 of size 15, 30 of size 16 | 12 | 0 |
| 93 | 521 of size 16, 1 of size 17 | 0 | 0 |

At each exceptional width at least one direction is impossible, so a periodic orbit cannot contain both cardinalities. For the enumeration, the smallest digit is fixed at zero. Digits are appended in increasing order, removing choices that would form a modular progression, including antipodal pairs in even modulus. A branch is pruned if even its remaining available digits could not cover every missing residue by forward reflection. A fully covered set has no possible extension because adding a covered digit would create a progression.

For a proposed transition from A to E, the interface test rejects low digits giving a progression at the three high indices in the shell theorem. It also tests the forced exclusions at the start of E. The initial row must contain zero. A candidate initial digit is forbidden if its reflection about a middle digit of A lands on a selected digit of E after subtracting the width. Every digit missing and ordinarily uncovered in E must be hit by at least one permitted initial digit. Allowing all permitted initial digits together gives a necessary test for any initial row. Consequently the positive numbers in the table are upper bounds on realizable transitions.

## Reproduction

Use Python 3 and a C++20 compiler supporting 128-bit unsigned integers. From this directory run

```bash
g++ -O3 -std=c++20 modular_masks.cpp -o /tmp/erdos271-shell-masks
/tmp/erdos271-shell-masks $(seq 2 94) > /tmp/erdos271-shell-masks.txt
for b in 83 84 86 93; do
    python shell_interfaces.py /tmp/erdos271-shell-masks.txt "$b"
done
```

The completed enumeration summaries are in [widths 2–63](runs/modscan.txt) and [widths 64–94](runs/modscan128.txt). The [83–92 masks](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-271-stanley-sequences/experiments/runs/mod83-92-all.txt) and [93 masks](runs/mod93-all.txt) let the interface checks be rerun immediately. In a mask line, the two decimal words encode the high and low 64 bits.

## Other searches

The [exploratory programs](exploratory/) and [run outputs](runs/) retain the attempted digit automata, finite-prefix synthesis, periodic-shell SAT checks and the direct tripling test on two-term seeds. Programs importing PySAT require the Python package `python-sat`. The source-search scripts record the queries behind the [prior-art audit](../prior-art.md).

* The base-four three-state, two-branch test excluded all 157,464 labeled transition tables. The longest missing-extension certificate used three digits. The [run output](runs/three-four-modes.txt) records the count.
* The exact alternating-shell search found no unequal-size solution in widths 2–35 when the two-period model held from the first positive row. The classification above also allows an arbitrary finite beginning.
* The binary search with six positive live states stopped without a final classification. The last logged checkpoint reached 15,800,000 transition tables. Earlier state-limit messages in exploratory runs are inconclusive by themselves. The [partial run](runs/binary-six.txt) preserves the cutoff.
* The tripling experiment compares two explicit finite prefixes. A first difference refutes that proposed identity for its seed. Agreement through the finite cutoff gives no infinite conclusion.

The research proofs are indexed [one directory up](../README.md).
