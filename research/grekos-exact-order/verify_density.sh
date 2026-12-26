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
check=(lean -j1 -M2400 -s64000 -DwarningAsError=true)
lean --version | grep -F 'version 4.35.0,'
mkdir Conjectures

# Compile the existing imports from source so the run needs only the
# project's pinned third-party dependencies, not a build of Conjectures.
prior=(GrekosGroupOrders GrekosGrowthUniform GrekosGrowthTranslatable)
for name in "${prior[@]}"; do
    echo "Checking Conjectures.$name"
    cp "$project/Conjectures/$name.lean" Conjectures/
    "${check[@]}" -o "Conjectures/$name.olean" "Conjectures/$name.lean"
done

modules=(GrekosScalarDefs GrekosScalarParams GrekosScalarAxes GrekosShortDefs
         GrekosShortParams GrekosShortProject GrekosShortCancel GrekosShortRepair
         GrekosShortBlocks GrekosScalarPairs GrekosScalarReflect GrekosShortRestart
         GrekosShortStep GrekosScalarSeed GrekosScalarRepair GrekosScalarRun
         GrekosScalarBox GrekosShortAssembly GrekosScalarBound GrekosScalarNat
         GrekosShortBound GrekosShortLog)
for name in "${modules[@]}"; do
    echo "Checking $name"
    cp "$here/$name.lean" .
    "${check[@]}" -o "$name.olean" "$name.lean"
done

cat > Audit.lean <<'LEAN'
import GrekosShortLog
open Pointwise GrekosScalar
open scoped symmDiff
variable {H : Type*} [AddCommGroup H] {h : ℕ}

example (hh : 3 ≤ h) (T A : Set H)
    (shift : ∀ g, {n | n ∈ T ∧ n - g ∉ T}.Finite) (base : (T \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard < 6 * (h-1)^2 * D (h-1) h + 1 :=
  by
    have sz := relative_bound hh T A shift base
    unfold dim N at sz
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ h)] at sz

example (hh : 3 ≤ h) (T A : Set H)
    (diff : ∀ g : H, ((T + {g}) ∆ T).Finite) (base : (T \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard < 2 * (16 * (h-1)^2) ^ (2^h) :=
  uniform_rate hh T A diff base

example (hh : 3 ≤ h) (T A : Set H)
    (closed : ∀ a ∈ T, ∀ b ∈ T, a+b ∈ T) (diff : T - T = Set.univ)
    (shift : ∀ a ∈ T, (T \ (T + {a})).Finite) (base : (T \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard < 2 * (16 * (h-1)^2) ^ (2^h) :=
  semigroup_rate hh T A closed diff shift base

example (hh : 3 ≤ h) (A : Set ℕ) (base : (Set.univ \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (Set.univ \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard < 2 * (16 * (h-1)^2) ^ (2^h) :=
  nat_rate hh A base

example {m : ℕ} (hm : 2 ≤ m) :
    6 * m^2 * D m (m+1) + 1 ≤ 2 * (16 * m^2)^(2^(m+1)) :=
  pool_size hm

example {m : ℕ} (hm : 2 ≤ m) :
    2*(16*m^2)^(2^(m+1)) ≤ 2^((64*(m+1))^(2*m^2)) ∧
    2^((64*(m+1))^(2*m^2)) ≤ 2^2^(10*m^3) :=
  compare_rates hm

example {Λ : Type*} [Fintype Λ] [DecidableEq Λ] [DecidableEq H] {m : ℕ}
    {T A : Set H} {pool : Finset H} (hm : 2 ≤ m)
    (hyp : GrekosOrderGrowth.Uniform.Hyp T A m pool)
    (size : m * N m ≤ pool.card) (u : Λ → H) :
    ∃ (z : H) (W : Finset Λ), Fintype.card Λ ≤ N m * W.card ∧
      ∀ w ∈ W, z + u w ∈ m • A := by
  simpa only [GrekosGroupOrders.nsmul_eq_sums] using seed hm hyp size u

example {b t : ℕ} (hb : 16 ≤ b) (hm : b^2 ≤ h-1) (ht : b = 2^t)
    (hn : (h-1)^2 ≤ 2^b) (T A : Set H)
    (shift : ∀ g, {n | n ∈ T ∧ n - g ∉ T}.Finite) (base : (T \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard ≤ 6*(h-1)^2*batchN (h-1) b :=
  short_relative_bound hb hm ht hn T A shift base

example {b t : ℕ} (hb : 16 ≤ b) (hm : b^2 ≤ h-1) (ht : b = 2^t)
    (hn : (h-1)^2 ≤ 2^b) (T A : Set H)
    (diff : ∀ g : H, ((T + {g}) ∆ T).Finite) (base : (T \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard ≤ 6*(h-1)^2*batchN (h-1) b :=
  short_uniform_rate hb hm ht hn T A diff base

example {b t : ℕ} (hb : 16 ≤ b) (hm : b^2 ≤ h-1) (ht : b = 2^t)
    (hn : (h-1)^2 ≤ 2^b) (T A : Set H)
    (closed : ∀ a ∈ T, ∀ v ∈ T, a+v ∈ T) (diff : T - T = Set.univ)
    (shift : ∀ a ∈ T, (T \ (T + {a})).Finite) (base : (T \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard ≤ 6*(h-1)^2*batchN (h-1) b :=
  short_semigroup_rate hb hm ht hn T A closed diff shift base

example {b t : ℕ} (hb : 16 ≤ b) (hm : b^2 ≤ h-1) (ht : b = 2^t)
    (hn : (h-1)^2 ≤ 2^b) (A : Set ℕ) (base : (Set.univ \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (Set.univ \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard ≤ 6*(h-1)^2*batchN (h-1) b :=
  short_nat_rate hb hm ht hn A base

example (hh : 3 ≤ h) (T A : Set H)
    (diff : ∀ g : H, ((T + {g}) ∆ T).Finite) (base : (T \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard < (2^19 * (Nat.clog 2 (h-1))^2)^(2^h) :=
  uniform_log_rate hh T A diff base

example (hh : 3 ≤ h) (T A : Set H)
    (closed : ∀ a ∈ T, ∀ b ∈ T, a+b ∈ T) (diff : T - T = Set.univ)
    (shift : ∀ a ∈ T, (T \ (T + {a})).Finite) (base : (T \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard < (2^19 * (Nat.clog 2 (h-1))^2)^(2^h) :=
  semigroup_log_rate hh T A closed diff shift base

example (hh : 3 ≤ h) (A : Set ℕ) (base : (Set.univ \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (Set.univ \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard < (2^19 * (Nat.clog 2 (h-1))^2)^(2^h) :=
  nat_log_rate hh A base

example {m : ℕ} (hm : 1024 ≤ m) :
    let b := 2 ^ (Nat.clog 2 (2 * Nat.clog 2 m))
    16 ≤ b ∧ b^2 ≤ m ∧ m^2 ≤ 2^b ∧ b < 4 * Nat.clog 2 m :=
  short_parameters hm

example {m : ℕ} (hm : 1024 ≤ m) :
    let b := 2 ^ (Nat.clog 2 (2 * Nat.clog 2 m))
    6*m^2*(256*b^2)^(2^(m+1)) < (2^13 * (Nat.clog 2 m)^2)^(2^(m+1)) :=
  short_size_log hm

example {n : ℕ} (hn : n < (2^19 * (Nat.clog 2 (h-1))^2)^(2^h)) :
    Nat.clog 2 (Nat.clog 2 n) ≤
      h + Nat.clog 2 (Nat.clog 2 (Nat.clog 2 (h-1))) + 5 :=
  clog_log_rate hn

example {Λ : Type*} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] [DecidableEq H]
    {m b t : ℕ} {T A : Set H} {pool : Finset H}
    (hb : 16 ≤ b) (hm : b^2 ≤ m) (ht : b = 2^t) (hn : m^2 ≤ 2^b)
    (hyp : GrekosOrderGrowth.Uniform.Hyp T A m pool)
    (size : m * (256*b^2)^(2^(m+1)) ≤ pool.card) (u : Λ → H) :
    ∃ (z : H) (W : Finset Λ), Fintype.card Λ ≤ (256*b^2)^(2^(m+1))*W.card ∧
      ∀ w ∈ W, z + u w ∈ m • A := by
  simpa only [batchN, GrekosGroupOrders.nsmul_eq_sums] using short_seed hb hm ht hn hyp size u

example {h : ℕ} (hh : 3 ≤ h) (A : Set ℕ) (base : (Set.univ \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (Set.univ \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ Nat.clog 2 (Nat.clog 2 E.ncard) ≤
      h + Nat.clog 2 (Nat.clog 2 (Nat.clog 2 (h-1))) + 5 := by
  obtain ⟨fin, sz⟩ := nat_log_rate hh A base
  exact ⟨fin, clog_log_rate (h := h) sz⟩

example {h : ℕ} (hh : 1025 ≤ h) (A : Set ℕ) (base : (Set.univ \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (Set.univ \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard < (2^13 * (Nat.clog 2 (h-1))^2)^(2^h) := by
  have large : 1024 ≤ h-1 := by omega
  obtain ⟨hb, hm, hn, _⟩ := short_parameters large
  obtain ⟨fin, sz⟩ := short_nat_rate hb hm rfl hn A base
  have fit := sz.trans_lt (short_size_log large)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ h)] at fit
  exact ⟨fin, fit⟩
LEAN

for name in "${modules[@]}"; do
    awk '/^theorem / { print "#print axioms GrekosScalar." $2 }' "$name.lean" >> Audit.lean
done
test "$(grep -c '^#print axioms ' Audit.lean)" -eq 53
"${check[@]}" Audit.lean | tee audit.txt
allowed='does not depend on any axioms$|depends on axioms: \[propext(, (Classical.choice, )?Quot.sound)?\]$'
test "$(grep -Ec "$allowed" audit.txt)" -eq 53
echo 'Checked thirteen deletion bounds, five parameter estimates, two table estimates and 53 axiom reports.'
leanchecker -v "${prior[@]/#/Conjectures.}" "${modules[@]}"
