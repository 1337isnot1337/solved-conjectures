# Lean finite-sieve arithmetic

[FiniteSievePrimeList.lean](FiniteSievePrimeList.lean) certifies a duplicate-free list of every prime up to 4,000,000. [FiniteSieveTotalsData.lean](FiniteSieveTotalsData.lean) checks the five exact inputs for all 740 sieve blocks. It consumes the certified list in 17 batches, checks the running sums, and matches each block's four cutoffs to those sums. [FiniteSieveTotals.lean](FiniteSieveTotals.lean) derives the funding, density, and scaled discrepancy bounds for every index from 100,000 through 4,000,000. The minimum checked bit margin is 463.

The [written proof](PROOF.md) gives the sieve argument. The Chinese-remainder decomposition, truncated inclusion–exclusion, and witness-existence argument still need Lean proofs.

Run from the repository root with the pinned toolchain.

```sh
cd lean
lake exe cache get Mathlib.Data.Rat.Cast.Order Mathlib.Data.Nat.Prime.Defs Mathlib.Data.List.Nodup
lake env sh <<'SH'
set -eu
src=../research/erdos-1095-uniform-lcm
build=$(mktemp -d)
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
modules="SieveBlockGeometry SieveMargins SieveMarginArithmetic SieveDensityCap
SievePrimeMask SievePrimeWindowsData SievePrimeWindowsSoundness
SievePrefixSums SievePrefixTrace FiniteSievePrefixProposal"
for module in $modules; do
  lean -DwarningAsError=true -j1 -s 131072 -R "$src" -o "$build/$module.olean" "$src/$module.lean"
done
for file in "$src"/SieveWindows[0-9][0-9].lean "$src"/SievePrefixBatch[0-9][0-9].lean; do
  module=$(basename "$file" .lean)
  lean -DwarningAsError=true -j1 -s 131072 -R "$src" -o "$build/$module.olean" "$file"
  leanchecker -v "$module"
done
endpoints="FiniteSievePrimeData FiniteSievePrimeList FiniteSieveTotalsData FiniteSieveTotals"
for module in $endpoints; do
  lean -DwarningAsError=true -j1 -s 131072 -R "$src" -o "$build/$module.olean" "$src/$module.lean"
done
for module in $modules $endpoints; do
  leanchecker -v "$module"
done
SH
```
