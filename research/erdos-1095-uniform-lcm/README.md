# The exact exceptions to the Erdős–Selfridge least-common-multiple bound

The only exceptions are **2, 3 and 6**. For every integer $`k\ge7`$, there is an integer $`n`$ strictly between $`k+1`$ and the least common multiple of $`1,\ldots,k`$ such that every prime divisor of $`\binom nk`$ exceeds $`k`$. The inequality also holds at 4 and 5. [Complete proof](PROOF.md)

Ecklund, Erdős and Selfridge introduced the least such integer $`g(k)`$ in 1974. On page 649 they suggested that $`g(k)<\mathrm{lcm}(1,\ldots,k)`$ throughout the range. Their table on page 647 already shows the small exceptions. In September 2026, Ethan Yang proved the inequality for every sufficiently large index and formalized that theorem in Lean. The result here makes the cutoff explicit and determines the entire exceptional set. The growth rate of $`g(k)`$ and the successive-ratio conjectures in Erdős problem 1095 remain open. [1974 paper](https://users.renyi.hu/~p_erdos/1974-01.pdf) · [Yang’s proof](https://github.com/ethn-y/erdos-1095-lean) · [Problem 1095](https://www.erdosproblems.com/1095)

A finite sieve based on Yang’s construction works for every $`k\ge4{,}000{,}000`$. Below that point, 740 interval certificates prove the required sieve estimates and 448 explicit witnesses cover the smallest range. The proof has received independent AI-agent review. The exact classification is a written, computer-assisted result without a Lean formalization. [Review and source audit](REVIEW.md) · [Integer sieve verifier](bridge.py) · [Witness verifier](witnesses.py) · [Witness data](cert.txt)

If you use this classification, please cite Cinna Davis’s project and the result record. Credit Ecklund, Erdős and Selfridge for the question and Ethan Yang for the eventual theorem and sieve construction. [Project](https://itsdavis.com/) · [Result source](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-1095-uniform-lcm)

## Lean residue-class discrepancy

[SieveResidueCounts.lean](SieveResidueCounts.lean) gives the exact count of a residue class among the first positive multipliers. For a disjoint union of classes whose moduli divide a common period, it bounds the difference between the actual and expected counts by the number of classes, with the common denominator cleared. The Chinese-remainder decomposition of the bad-set intersections and the truncated inclusion–exclusion argument still need Lean proofs.

Run from the repository root with the pinned toolchain.

```sh
cd lean
lake env sh <<'SH'
set -eu
src=../research/erdos-1095-uniform-lcm
build=$(mktemp -d)
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
lean -DwarningAsError=true -R "$src" -o "$build/SieveResidueCounts.olean" "$src/SieveResidueCounts.lean"
leanchecker -v SieveResidueCounts
SH
```
