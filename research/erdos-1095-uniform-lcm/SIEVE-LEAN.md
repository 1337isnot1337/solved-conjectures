# Lean verification of the finite-sieve construction and witness

[SieveConstructionModulus.lean](SieveConstructionModulus.lean) uses the [shared block geometry](SieveBlockGeometry.lean) and defines the small and omitted prime products directly from the intervals in the [written proof](PROOF.md). It verifies that the omitted product divides the interval LCM and that the construction modulus is positive. It proves that the modulus contains an extra power of every small prime, has exponent one at each retained prime, and is coprime to every omitted prime.

[SieveWitnessFromMultiplier.lean](SieveWitnessFromMultiplier.lean) proves that a positive multiplier within the product budget yields an Erdős–Selfridge witness if it avoids binomial divisibility at every prime above the cutoff and at most the index. The proof establishes both strict size bounds and excludes the small primes. Showing that every finite block has a multiplier satisfying those premises remains a separate step.

The proofs import [Ethan Yang's arithmetic lemmas at e06b3e65](https://github.com/ethn-y/erdos-1095-lean/tree/e06b3e658c486b4aa16d0dcf738370fcd84fcd5c/Erdos1095/Arithmetic). The temporary checkout below adapts imports for this repository's pinned Mathlib version.

Run from the repository root with the pinned Lean toolchain.

```sh
set -eu
tmp=$(mktemp -d)
yang="$tmp/yang"
build="$tmp/build"
git clone https://github.com/ethn-y/erdos-1095-lean.git "$yang"
git -C "$yang" checkout --detach e06b3e658c486b4aa16d0dcf738370fcd84fcd5c
python3 - "$yang" <<'PY'
from pathlib import Path
import sys

root = Path(sys.argv[1]) / "Erdos1095"
changes = {
    "Basic.lean": (
        "import Mathlib.Tactic",
        "import Mathlib.Tactic.NormNum",
    ),
    "Arithmetic/Lcm.lean": (
        "import Mathlib.RingTheory.Coprime.Lemmas",
        "import Mathlib.RingTheory.Coprime.Lemmas\n"
        "import Mathlib.Tactic.NormNum\nimport Mathlib.Data.Nat.Log",
    ),
    "Arithmetic/Lucas.lean": (
        "import Mathlib.Data.Nat.Choose.Lucas",
        "import Mathlib.Data.Nat.Choose.Lucas\nimport Mathlib.Tactic.Linarith",
    ),
    "Arithmetic/ResidueCounts.lean": (
        "import Mathlib.Tactic",
        "import Mathlib.Tactic.Ring",
    ),
    "Arithmetic/Forbidden.lean": (
        "import Erdos1095.Arithmetic.ResidueCounts",
        "import Erdos1095.Arithmetic.ResidueCounts\nimport Mathlib.Tactic.NormNum",
    ),
}
for name, (old, new) in changes.items():
    path = root / name
    source = path.read_text()
    assert source.count(old + "\n") == 1
    path.write_text(source.replace(old + "\n", new + "\n"))
PY
mkdir -p "$build/Erdos1095/Arithmetic"
cd lean
modules="Statement Basic Arithmetic/Lcm Arithmetic/Lucas Arithmetic/ResidueCounts Arithmetic/Forbidden"
for module in $modules; do
  sed -n 's/^import \(Mathlib\.[^ ]*\)$/\1/p' "$yang/Erdos1095/$module.lean"
done > "$tmp/cache-roots"
lake exe cache get $(sort -u "$tmp/cache-roots")
lake env sh -eu -s "$yang" "$build" "$modules" <<'SH'
yang=$1
build=$2
modules=$3
src=../research/erdos-1095-uniform-lcm
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
for module in $modules; do
  file="Erdos1095/$module"
  lean -j1 -R "$yang" -o "$build/$file.olean" "$yang/$file.lean"
done
for module in SieveBlockGeometry SieveConstructionModulus SieveWitnessFromMultiplier; do
  lean -DwarningAsError=true -j1 -R "$src" -o "$build/$module.olean" "$src/$module.lean"
done
leanchecker -v SieveConstructionModulus SieveWitnessFromMultiplier
SH
```
