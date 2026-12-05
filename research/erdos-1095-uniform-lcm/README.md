# The exact exceptions to the Erdős–Selfridge least-common-multiple bound

The only exceptions are **2, 3 and 6**. For every integer $`k\ge7`$, there is an integer $`n`$ strictly between $`k+1`$ and the least common multiple of $`1,\ldots,k`$ such that every prime divisor of $`\binom nk`$ exceeds $`k`$. The inequality also holds at 4 and 5. [Complete proof](PROOF.md)

Ecklund, Erdős and Selfridge introduced the least such integer $`g(k)`$ in 1974. On page 649 they suggested that $`g(k)<\mathrm{lcm}(1,\ldots,k)`$ throughout the range. Their table on page 647 already shows the small exceptions. In September 2026, Ethan Yang proved the inequality for every sufficiently large index and formalized that theorem in Lean. The result here makes the cutoff explicit and determines the entire exceptional set. The growth rate of $`g(k)`$ and the successive-ratio conjectures in Erdős problem 1095 remain open. [1974 paper](https://users.renyi.hu/~p_erdos/1974-01.pdf) · [Yang’s proof](https://github.com/ethn-y/erdos-1095-lean) · [Problem 1095](https://www.erdosproblems.com/1095)

A finite sieve based on Yang’s construction works for every $`k\ge4{,}000{,}000`$. Below that point, 740 interval certificates prove the required sieve estimates and 448 explicit witnesses cover the smallest range. The proof has received independent AI-agent review. The full classification has a written, computer-assisted proof. [Review and source audit](REVIEW.md) · [Integer sieve verifier](bridge.py) · [Witness verifier](witnesses.py) · [Witness data](cert.txt)

If you use this classification, please cite Cinna Davis’s project and the result record. Credit Ecklund, Erdős and Selfridge for the question and Ethan Yang for the eventual theorem and sieve construction. [Project](https://itsdavis.com/) · [Result source](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-1095-uniform-lcm)

## Lean interval-certificate checkpoint

[IntervalDigits.lean](IntervalDigits.lean) proves the general digit bound used by `witnesses.py`. The [Lucas bridge](IntervalWitnesses.lean) turns it into a proof of the source binomial witness condition. The [certificate checker](CertificateRows.lean) reconstructs witnesses from the original file in small batches. Its executable least common multiple is proved equal to the source least common multiple. The first 64 rows cover every index from 7 through 527.

[SmallIndices.lean](SmallIndices.lean) proves that the least admissible values for indices 2 through 6 are 6, 7, 7, 23 and 62, respectively. It combines both checks in `witness_through_527_iff`, which gives exactly the three exceptions 2, 3 and 6 among indices 2 through 527. The other 384 witness rows and the sieve ranges remain to be formalized.

All four files passed strict compilation and stock-kernel replay with the pinned Lean and Mathlib toolchain. The source-level endpoints depend only on `propext`, `Classical.choice` and `Quot.sound`. Run from the repository root.

```sh
cd lean
lake exe cache get Mathlib.Data.Nat.Choose.Lucas Mathlib.Data.Nat.Prime.Factorial \
  Mathlib.Algebra.GCDMonoid.Finset Mathlib.Order.Interval.Finset.Nat
lake env sh <<'SH'
set -eu
src=../research/erdos-1095-uniform-lcm
build=$(mktemp -d)
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
for module in IntervalDigits IntervalWitnesses CertificateRows SmallIndices; do
  lean -DwarningAsError=true -j1 -s 65536 -R "$src" -o "$build/$module.olean" "$src/$module.lean"
done
leanchecker -v IntervalDigits IntervalWitnesses CertificateRows SmallIndices
SH
```
