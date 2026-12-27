#!/usr/bin/env bash
# From lean/ run lake env bash ../research/grekos-exact-order/verify_four.sh.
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

# Rebuild the existing dependencies directly from the checked-out sources.
mkdir -p Conjectures/GrekosOrderGrowth
prior=(GrekosGrowthDefs GrekosGrowthBlock GrekosGrowthDigits GrekosGrowthCarry
       GrekosGrowthSeparation GrekosGrowthLift GrekosGrowthMark
       GrekosOrderGrowth.Cyclic GrekosOrderGrowth)
for name in "${prior[@]}"; do
    echo "Checking Conjectures.$name"
    path="Conjectures/${name//./\/}"
    cp "$project/$path.lean" "$path.lean"
    "${check[@]}" -o "$path.olean" "$path.lean"
done

modules=(GrekosFourDefs GrekosFourBands GrekosFourCover GrekosFourIsolation
         GrekosFourMark GrekosFourLimit GrekosFourOrder)
for name in "${modules[@]}"; do
    echo "Checking $name"
    cp "$here/$name.lean" .
    "${check[@]}" -o "$name.olean" "$name.lean"
done

cat >Audit.lean <<'LEAN'
import GrekosFourOrder
open GrekosFour GrekosOrderGrowth GrekosOrderGrowth.Block
open scoped Pointwise

example {A : Set ℕ} {k n : ℕ} :
    (∃ x : Fin k → ℕ, (∀ i, x i ∈ A) ∧ ∑ i, x i = n) ↔ n ∈ k • A :=
  rep_iff_mem

example {X M : ℕ} (xp : 0 < X) (large : 40 < M) :
    ∃ b : ℕ, X ≤ b ∧ X ∣ b ∧ (∀ i < 17, digit X M i b = 16) ∧
      (∀ i, 17 ≤ i → i < 34 → digit X M i b = 8) :=
  exists_bands xp large

example {P : Set ℕ} {m n : ℕ} (op : Ordinary P 5 m) (R : ℕ)
    (hn : 4*(R+m) ≤ n) : n ∈ (4 : ℕ) • {x | R < x ∧ x ∈ P} :=
  rep_iff_mem.mp (tail_four op R hn)

example {P : Set ℕ} {m R X M L n : ℕ} {B : Finset ℕ} (op : Ordinary P 5 m)
    (hd : m ∣ X) (high : R < X) (wide : 4*(R+m) ≤ X) (s : Alphabet 5 M B)
    (hn : X ≤ n) : n ∈ (4 : ℕ) • {x | R < x ∧ x ∈ P ∧ (bad X M B L x).card ≤ 2} :=
  rep_iff_mem.mp (cover_four op hd high wide s L hn)

example {A : Set ℕ} {X M b : ℕ} {B : Finset ℕ} (s : Alphabet 5 M B)
    (first : ∀ i < 17, digit X M i b = 16)
    (second : ∀ i, 17 ≤ i → i < 34 → digit X M i b = 8)
    (few : ∀ a ∈ A, a ≠ b → (bad X M B 34 a).card ≤ 2) :
    ∀ u ∈ A, ∀ v ∈ A, b + u + v ∉ (3 : ℕ) • (A \ {b}) :=
  triple_isolation s first second few

example (s : Stage) : ∃ t : Stage, (∀ x ≤ s.R, x ∈ s.A ↔ x ∈ t.A) ∧
    ∃ b > s.R, t.C = insert b s.C :=
  mark_extension s

example {A B : Set ℕ} {k n : ℕ} (same : ∀ x ≤ n, x ∈ A ↔ x ∈ B) :
    n ∈ k • A ↔ n ∈ k • B :=
  prefix_sums same

example (gap : GapExtension) :
    ∃ A : Set ℕ, 0 ∈ A ∧ 1 ∈ A ∧ (4 : ℕ) • A = Set.univ ∧
      {b : ℕ | b ∈ A ∧ 1 < b ∧ (∀ u ∈ A, ∀ v ∈ A, b+u+v ∉ (3 : ℕ) • (A \ {b})) ∧
        ((6 : ℕ) • (A \ {b}))ᶜ.Infinite}.Infinite :=
  protected_limit mark_extension gap

example (gap : GapExtension) :
    ∃ A : Set ℕ, (4 : ℕ) • A = Set.univ ∧
      {b : ℕ | b ∈ A ∧ ((6 : ℕ) • (A \ {b}))ᶜ.Infinite}.Infinite :=
  GrekosFour.limit mark_extension gap

example (w : ∃ A : Set ℕ, (4 : ℕ) • A = Set.univ ∧
    {b : ℕ | b ∈ A ∧ ((6 : ℕ) • (A \ {b}))ᶜ.Infinite}.Infinite) : S 4 = 7 :=
  order_four_of_witness w

example (gap : ∀ s : Stage, ∀ b ∈ s.C, ∃ t : Stage,
    (∀ x ≤ s.R, x ∈ s.A ↔ x ∈ t.A) ∧ t.C = s.C ∧
    ∃ N > s.R, N ≤ t.R ∧ N ∉ (6 : ℕ) • (t.A \ {b})) : S 4 = 7 :=
  order_four_of_gap_extension gap

-- Independently expand the entire remaining assumption, including the
-- periodic tail, the fourfold residue condition and triple protection.
private def Valid (A : Set ℕ) (R : ℕ) (C : Finset ℕ) : Prop :=
  1 ≤ R ∧ 0 ∈ A ∧ 1 ∈ A ∧
  (∀ c ∈ C, c ∈ A ∧ 1 < c ∧ c ≤ R) ∧
  (∀ c ∈ C, ∀ u ∈ A, ∀ v ∈ A, c + u + v ∉ (3 : ℕ) • (A \ {c})) ∧
  (4 : ℕ) • A = Set.univ ∧
  ∃ (d : ℕ) (P : Set ℕ), 0 < d ∧ 0 ∈ P ∧
    (∀ x y : ℕ, x ≡ y [MOD d] → (x ∈ P ↔ y ∈ P)) ∧
    (∀ y : ℕ, ∃ z ∈ (4 : ℕ) • P, z ≡ y [MOD d]) ∧
    (∀ x > R, x ∈ A ↔ x ∈ P)

private theorem unpack (s : Stage) : Valid s.A s.R s.C := by
  obtain ⟨d, P, op, tail⟩ := s.tail
  refine ⟨s.low, s.zero, s.one, s.marks, s.protect, s.full,
    d, P, op.pos, op.zero, op.periodic, ?_, tail⟩
  intro y
  obtain ⟨x, mem, eq⟩ := op.full y
  exact ⟨_, rep_iff_mem.mp ⟨x, mem, rfl⟩, eq⟩

private def pack {A R C} (h : Valid A R C) : Stage where
  A := A
  R := R
  C := C
  low := h.1
  zero := h.2.1
  one := h.2.2.1
  marks := h.2.2.2.1
  protect := h.2.2.2.2.1
  full := h.2.2.2.2.2.1
  tail := by
    obtain ⟨d, P, pos, zero, periodic, full, tail⟩ := h.2.2.2.2.2.2
    refine ⟨d, P, ⟨pos, zero, periodic, ?_⟩, tail⟩
    intro y
    obtain ⟨z, mem, eq⟩ := full y
    obtain ⟨x, hx, rfl⟩ := rep_iff_mem.mpr mem
    exact ⟨x, hx, eq⟩

example : GapExtension ↔
    ∀ (A : Set ℕ) (R : ℕ) (C : Finset ℕ), Valid A R C → ∀ b ∈ C,
      ∃ (B : Set ℕ) (R' : ℕ), Valid B R' C ∧ (∀ x ≤ R, x ∈ A ↔ x ∈ B) ∧
      ∃ N > R, N ≤ R' ∧ N ∉ (6 : ℕ) • (B \ {b}) := by
  constructor
  · intro gap A R C h b hb
    obtain ⟨t, same, marks, miss⟩ := gap (pack h) b hb
    change t.C = C at marks
    exact ⟨t.A, t.R, marks ▸ unpack t, same, miss⟩
  intro gap s b hb
  obtain ⟨B, R, h, same, miss⟩ := gap s.A s.R s.C (unpack s) b hb
  exact ⟨pack h, same, rfl, miss⟩
LEAN

for name in "${modules[@]}"; do
    awk '/^theorem / { print "#print axioms GrekosFour." $2 }' "$name.lean" >>Audit.lean
done
test "$(grep -c '^#print axioms ' Audit.lean)" -eq 11
"${check[@]}" Audit.lean | tee audit.txt
allowed='does not depend on any axioms$|depends on axioms: \[propext(, (Classical.choice, )?Quot.sound)?\]$'
test "$(grep -Ec "$allowed" audit.txt)" -eq 11
echo 'Checked eleven theorem signatures, the expanded gap hypothesis and eleven axiom reports.'
leanchecker -v "${prior[@]/#/Conjectures.}" "${modules[@]}"
