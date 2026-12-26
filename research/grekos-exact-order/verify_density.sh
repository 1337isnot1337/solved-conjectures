#!/usr/bin/env bash
# From lean/ run lake env bash ../research/grekos-exact-order/verify_density.sh.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
project="$here/../../lean"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH"
export LEAN_NUM_THREADS=1
check=(lean -j1 -M3600 -s64000 -DwarningAsError=true)
lean --version | grep -F 'version 4.35.0,'
mkdir Conjectures

# Compile the existing imports from source so the run needs only the
# project's pinned third-party dependencies, not a build of Conjectures.
prior=(GrekosGroupOrders GrekosGrowthUniform GrekosUniformArray GrekosUniformSides
       GrekosGrowthTranslatable)
for name in "${prior[@]}"; do
    echo "Checking Conjectures.$name"
    cp "$project/Conjectures/$name.lean" Conjectures/
    "${check[@]}" -o "Conjectures/$name.olean" "Conjectures/$name.lean"
done

modules=(GrekosDensity GrekosDensityDefs GrekosDensityPairs GrekosDensityScale
         GrekosDensityReflect GrekosDensityCandidate GrekosDensityGrow GrekosDensityGrid
         GrekosDensityCenter GrekosDensityShifts GrekosDensityMoves GrekosDensityThin GrekosDensityExpand
         GrekosDensityGain GrekosDensityRounds GrekosDensityBound GrekosDensityNat)
for name in "${modules[@]}"; do
    echo "Checking $name"
    cp "$here/$name.lean" .
    "${check[@]}" -o "$name.olean" "$name.lean"
done

cat > Audit.lean <<'LEAN'
import GrekosDensityNat
open Pointwise GrekosDensity
open scoped symmDiff
variable {H : Type*} [AddCommGroup H] {h : ℕ}

example (hh : 3 ≤ h) (T A : Set H)
    (shift : ∀ g, {n | n ∈ T ∧ n - g ∉ T}.Finite) (base : (T \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard < (2 * P (h-1)) * N (h-1) :=
  relative_bound hh T A shift base

example (hh : 3 ≤ h) (T A : Set H)
    (diff : ∀ g : H, ((T + {g}) ∆ T).Finite) (base : (T \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard < 2 ^ (2 ^ (10 * (h-1)^3)) :=
  uniform_bound hh T A diff base

example (hh : 3 ≤ h) (T A : Set H)
    (closed : ∀ a ∈ T, ∀ b ∈ T, a+b ∈ T) (diff : T - T = Set.univ)
    (shift : ∀ a ∈ T, (T \ (T + {a})).Finite) (base : (T \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard < 2 ^ (2 ^ (10 * (h-1)^3)) :=
  semigroup_bound hh T A closed diff shift base

example (hh : 3 ≤ h) (A : Set ℕ) (base : (Set.univ \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (Set.univ \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard < 2 ^ (2 ^ (10 * (h-1)^3)) :=
  nat_bound hh A base

example (hh : 33 ≤ h) (T A : Set H)
    (diff : ∀ g : H, ((T + {g}) ∆ T).Finite) (base : (T \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard < 2 ^ (2 ^ (((b (h-1) + 32) * (h-1)^3) / (4 * b (h-1)))) :=
  uniform_rate hh T A diff base

example (hh : 33 ≤ h) (T A : Set H)
    (closed : ∀ a ∈ T, ∀ b ∈ T, a+b ∈ T) (diff : T - T = Set.univ)
    (shift : ∀ a ∈ T, (T \ (T + {a})).Finite) (base : (T \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard < 2 ^ (2 ^ (((b (h-1) + 32) * (h-1)^3) / (4 * b (h-1)))) :=
  semigroup_rate hh T A closed diff shift base

example (hh : 33 ≤ h) (A : Set ℕ) (base : (Set.univ \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (Set.univ \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard < 2 ^ (2 ^ (((b (h-1) + 32) * (h-1)^3) / (4 * b (h-1)))) :=
  nat_rate hh A base

example (m : ℕ) : m < 16 * (b m + 1)^3 := b_growth m

example {m : ℕ} (hm : 32 ≤ m) :
    (2 * P m) * N m ≤ 2 ^ (2 ^ (((b m + 32) * m^3) / (4 * b m))) :=
  pool_rate hm
LEAN

for name in "${modules[@]}"; do
    awk '/^theorem / { print "#print axioms GrekosDensity." $2 }' "$name.lean" >> Audit.lean
done
test "$(grep -c '^#print axioms ' Audit.lean)" -eq 55
"${check[@]}" Audit.lean | tee audit.txt
allowed='does not depend on any axioms$|depends on axioms: \[propext(, (Classical.choice, )?Quot.sound)?\]$'
test "$(grep -Ec "$allowed" audit.txt)" -eq 55
echo 'Checked seven deletion bounds, two parameter estimates and 55 axiom reports.'
leanchecker -v "${prior[@]/#/Conjectures.}" "${modules[@]}"
