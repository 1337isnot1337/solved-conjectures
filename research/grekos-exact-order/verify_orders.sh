#!/usr/bin/env bash
# From lean/ run lake env bash ../research/grekos-exact-order/verify_orders.sh.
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

modules=(GrekosExactDefs GrekosExactBands GrekosExactCover GrekosExactIsolation
         GrekosExactMark GrekosExactLimit GrekosExactOrder GrekosExactLeast
         GrekosExactTail GrekosExactTailIff GrekosExactCertificate
         GrekosFourMoments GrekosFourCarries GrekosFourResets
         GrekosSixLift GrekosSixSample GrekosSixGuard GrekosBinary
         GrekosScheduleReset GrekosScheduleSample GrekosScheduleBlocks GrekosScheduleSpace
         GrekosGuardWindows GrekosGuardDigits GrekosGuardIntervals
         GrekosVerifyAssignment GrekosVerifyLocal GrekosVerify
         GrekosComposeModel GrekosComposeProbes GrekosComposeTests GrekosComposeReadings
         GrekosComposePins
         GrekosHeightPair GrekosHeightClip GrekosHeightDigits GrekosHeightRows
         GrekosHeightAnchor GrekosHeightCover GrekosHeightRadix GrekosHeightPerturb GrekosHeightGuard)
test "${#modules[@]}" -eq 42
for name in "${modules[@]}"; do
    echo "Checking $name"
    cp "$here/$name.lean" .
    "${check[@]}" -o "$name.olean" "$name.lean"
done

cat >Audit.lean <<'LEAN'
import GrekosExactOrder
import GrekosExactLeast
import GrekosExactCertificate
import GrekosFourMoments
import GrekosFourResets
import GrekosSixLift
import GrekosSixSample
import GrekosSixGuard
import GrekosBinary
import GrekosScheduleReset
import GrekosScheduleSpace
import GrekosGuardIntervals
import GrekosVerify
import GrekosComposePins
import GrekosHeightCover
import GrekosHeightRadix
import GrekosHeightGuard
open GrekosFour GrekosOrderGrowth GrekosOrderGrowth.Block
open scoped Pointwise

section OrderChecks
open GrekosExact
variable {h : ℕ}

example {A : Set ℕ} {k n : ℕ} :
    (∃ x : Fin k → ℕ, (∀ i, x i ∈ A) ∧ ∑ i, x i = n) ↔ n ∈ k • A :=
  rep_iff_mem

example {X M : ℕ} {B : Finset ℕ} (hh : 3 ≤ h) (xp : 0 < X) (s : Alphabet (h+1) M B) :
    ∃ b : ℕ, X ≤ b ∧ X ∣ b ∧ ∀ r, 1 ≤ r → r ≤ h-1 →
      ∀ i, (r-1)*(4*h) ≤ i → i < r*(4*h) → digit X M i b = 4*(h+1)/r :=
  exists_bands hh xp s

example {P : Set ℕ} {m n : ℕ} (op : Ordinary P (h+1) m) (hh : 1 ≤ h) (R : ℕ)
    (hn : h*(R+m) ≤ n) : n ∈ h • {x | R < x ∧ x ∈ P} :=
  rep_iff_mem.mp (tail_exact op hh R hn)

example {P : Set ℕ} {m R X M L n : ℕ} {B : Finset ℕ} (op : Ordinary P (h+1) m)
    (hh : 3 ≤ h) (hd : m ∣ X) (high : R < X) (wide : h*(R+m) ≤ X) (s : Alphabet (h+1) M B)
    (hn : X ≤ n) : n ∈ h • {x | R < x ∧ x ∈ P ∧ (bad X M B L x).card ≤ 2} :=
  rep_iff_mem.mp (cover_exact op hh hd high wide s L hn)

example {A : Set ℕ} {X M b : ℕ} {B : Finset ℕ} (hh : 3 ≤ h) (s : Alphabet (h+1) M B)
    (digits : ∀ r, 1 ≤ r → r ≤ h-1 → ∀ i, (r-1)*(4*h) ≤ i → i < r*(4*h) →
      digit X M i b = 4*(h+1)/r)
    (few : ∀ a ∈ A, a ≠ b → (bad X M B ((h-1)*(4*h)) a).card ≤ 2) :
    ∀ x ∈ (h-2) • A, b+x ∉ (h-1) • (A \ {b}) :=
  isolation hh s digits few

example (hh : 3 ≤ h) (s : Stage h) : ∃ t : Stage h, (∀ x ≤ s.R, x ∈ s.A ↔ x ∈ t.A) ∧
    ∃ b > s.R, t.C = insert b s.C :=
  mark_extension hh s

example {A B : Set ℕ} {k n : ℕ} (same : ∀ x ≤ n, x ∈ A ↔ x ∈ B) :
    n ∈ k • A ↔ n ∈ k • B :=
  prefix_sums same

example (hh : 3 ≤ h) (gap : GapExtension h) :
    ∃ A : Set ℕ, 0 ∈ A ∧ 1 ∈ A ∧ h • A = Set.univ ∧
      {b : ℕ | b ∈ A ∧ 1 < b ∧ (∀ x ∈ (h-2) • A, b+x ∉ (h-1) • (A \ {b})) ∧
        ((2*h-2) • (A \ {b}))ᶜ.Infinite}.Infinite :=
  protected_limit hh (mark_extension hh) gap

example (hh : 3 ≤ h) (gap : GapExtension h) :
    ∃ A : Set ℕ, h • A = Set.univ ∧
      {b : ℕ | b ∈ A ∧ ((2*h-2) • (A \ {b}))ᶜ.Infinite}.Infinite :=
  GrekosExact.limit hh (mark_extension hh) gap

example (hh : 3 ≤ h) (w : ∃ A : Set ℕ, h • A = Set.univ ∧
    {b : ℕ | b ∈ A ∧ ((2*h-2) • (A \ {b}))ᶜ.Infinite}.Infinite) :
    S h = ((2*h-1 : ℕ) : ℕ∞) :=
  order_of_witness hh w

example (hh : 3 ≤ h) (gap : ∀ s : Stage h, ∀ b ∈ s.C, ∃ t : Stage h,
    (∀ x ≤ s.R, x ∈ s.A ↔ x ∈ t.A) ∧ t.C = s.C ∧
    ∃ N > s.R, N ≤ t.R ∧ N ∉ (2*h-2) • (t.A \ {b})) :
    S h = ((2*h-1 : ℕ) : ℕ∞) :=
  order_of_gap_extension hh gap

-- Independently expand the entire remaining assumption, including the
-- periodic tail, the h-fold residue condition and protection at order h−1.
private def Valid (h : ℕ) (A : Set ℕ) (R : ℕ) (C : Finset ℕ) : Prop :=
  1 ≤ R ∧ 0 ∈ A ∧ 1 ∈ A ∧
  (∀ c ∈ C, c ∈ A ∧ 1 < c ∧ c ≤ R) ∧
  (∀ c ∈ C, ∀ x ∈ (h-2) • A, c+x ∉ (h-1) • (A \ {c})) ∧
  h • A = Set.univ ∧
  ∃ (d : ℕ) (P : Set ℕ), 0 < d ∧ 0 ∈ P ∧
    (∀ x y : ℕ, x ≡ y [MOD d] → (x ∈ P ↔ y ∈ P)) ∧
    (∀ y : ℕ, ∃ z ∈ h • P, z ≡ y [MOD d]) ∧
    (∀ x > R, x ∈ A ↔ x ∈ P)

private theorem unpack (s : Stage h) : Valid h s.A s.R s.C := by
  obtain ⟨d, P, op, tail⟩ := s.tail
  refine ⟨s.low, s.zero, s.one, s.marks, s.protect, s.full,
    d, P, op.pos, op.zero, op.periodic, ?_, tail⟩
  intro y
  obtain ⟨x, mem, eq⟩ := op.full y
  exact ⟨_, rep_iff_mem.mp ⟨x, mem, rfl⟩, eq⟩

private def pack {A R C} (p : Valid h A R C) : Stage h where
  A := A
  R := R
  C := C
  low := p.1
  zero := p.2.1
  one := p.2.2.1
  marks := p.2.2.2.1
  protect := p.2.2.2.2.1
  full := p.2.2.2.2.2.1
  tail := by
    obtain ⟨d, P, pos, zero, periodic, full, tail⟩ := p.2.2.2.2.2.2
    refine ⟨d, P, ⟨pos, zero, periodic, ?_⟩, tail⟩
    intro y
    obtain ⟨z, mem, eq⟩ := full y
    obtain ⟨x, hx, rfl⟩ := rep_iff_mem.mpr mem
    exact ⟨x, hx, eq⟩

example {A : Set ℕ} {R : ℕ} {C : Finset ℕ} :
    Valid h A R C ↔ ∃ s : Stage h, s.A = A ∧ s.R = R ∧ s.C = C := by
  refine ⟨fun ok => ⟨pack ok, rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨s, rfl, rfl, rfl⟩
  exact unpack s

example : GapExtension h ↔
    ∀ (A : Set ℕ) (R : ℕ) (C : Finset ℕ), Valid h A R C → ∀ b ∈ C,
      ∃ (B : Set ℕ) (R' : ℕ), Valid h B R' C ∧ (∀ x ≤ R, x ∈ A ↔ x ∈ B) ∧
      ∃ N > R, N ≤ R' ∧ N ∉ (2*h-2) • (B \ {b}) := by
  constructor
  · intro gap A R C valid b hb
    obtain ⟨t, same, marks, miss⟩ := gap (pack valid) b hb
    change t.C = C at marks
    exact ⟨t.A, t.R, marks ▸ unpack t, same, miss⟩
  intro gap s b hb
  obtain ⟨B, R, valid, same, miss⟩ := gap s.A s.R s.C (unpack s) b hb
  exact ⟨pack valid, same, rfl, miss⟩

-- Check the three explicit orders, including the number of summands after deletion.
example (gap : ∀ s : Stage 4, ∀ b ∈ s.C, ∃ t : Stage 4,
    (∀ x ≤ s.R, x ∈ s.A ↔ x ∈ t.A) ∧ t.C = s.C ∧
    ∃ N > s.R, N ≤ t.R ∧ N ∉ (6 : ℕ) • (t.A \ {b})) : S 4 = 7 :=
  order_of_gap_extension (h := 4) (by decide) gap

example (gap : ∀ s : Stage 5, ∀ b ∈ s.C, ∃ t : Stage 5,
    (∀ x ≤ s.R, x ∈ s.A ↔ x ∈ t.A) ∧ t.C = s.C ∧
    ∃ N > s.R, N ≤ t.R ∧ N ∉ (8 : ℕ) • (t.A \ {b})) : S 5 = 9 :=
  order_of_gap_extension (h := 5) (by decide) gap

example (gap : ∀ s : Stage 6, ∀ b ∈ s.C, ∃ t : Stage 6,
    (∀ x ≤ s.R, x ∈ s.A ↔ x ∈ t.A) ∧ t.C = s.C ∧
    ∃ N > s.R, N ≤ t.R ∧ N ∉ (10 : ℕ) • (t.A \ {b})) : S 6 = 11 :=
  order_of_gap_extension (h := 6) (by decide) gap

example {A : Set ℕ} {c : ℕ} : Protected 4 A c ↔
    ∀ u ∈ A, ∀ v ∈ A, c+u+v ∉ (3 : ℕ) • (A \ {c}) := by
  change (∀ x ∈ (2 : ℕ) • A, c+x ∉ (3 : ℕ) • (A \ {c})) ↔ _
  rw [two_nsmul]
  constructor
  · intro h u hu v hv
    rw [add_assoc]
    exact h _ ⟨u, hu, v, hv, rfl⟩
  rintro h _ ⟨u, hu, v, hv, rfl⟩
  rw [← add_assoc]
  exact h u hu v hv

example {A : Set ℕ} {c : ℕ} : Protected 5 A c ↔
    ∀ u ∈ A, ∀ v ∈ A, ∀ w ∈ A, c+u+v+w ∉ (4 : ℕ) • (A \ {c}) := by
  change (∀ x ∈ (2+1 : ℕ) • A, c+x ∉ (4 : ℕ) • (A \ {c})) ↔ _
  rw [succ_nsmul, two_nsmul]
  constructor
  · intro h u hu v hv w hw
    rw [add_assoc c u v, add_assoc]
    exact h _ ⟨u+v, ⟨u, hu, v, hv, rfl⟩, w, hw, rfl⟩
  rintro h _ ⟨_, ⟨u, hu, v, hv, rfl⟩, w, hw, rfl⟩
  rw [← add_assoc, ← add_assoc]
  exact h u hu v hv w hw

section LeastChecks
variable {A : Set ℕ} {b : ℕ}

example (zero : 0 ∈ A) (one : 1 ∈ A) (full : h • A = Set.univ) (hb : 1 < b) :
    (h * b) • (A \ {b}) = Set.univ :=
  delete_full zero one full hb

example (hh : 2 ≤ h) (gaps : (h • (A \ {b}))ᶜ.Infinite)
    (F : Finset ℕ) (many : h ≤ F.card)
    (safe : ∀ c ∈ F, c ∈ A \ {b} ∧ Protected h A c) :
    ((h-1) • A)ᶜ.Infinite :=
  lower_omissions hh gaps F many safe

example (hh : 3 ≤ h) (zero : 0 ∈ A)
    (marks : {b : ℕ | b ∈ A ∧ 1 < b ∧ Protected h A b ∧
      ((2*h-2) • (A \ {b}))ᶜ.Infinite}.Infinite) :
    ∀ k < h, (k • A)ᶜ.Infinite :=
  least_of_protected hh zero marks

example (hh : 3 ≤ h) (gap : GapExtension h) :
    ∃ A : Set ℕ, 0 ∈ A ∧ 1 ∈ A ∧ h • A = Set.univ ∧
      (∀ k < h, (k • A)ᶜ.Infinite) ∧
      {b : ℕ | b ∈ A ∧ 1 < b ∧ Protected h A b ∧
        ((2*h-2) • (A \ {b}))ᶜ.Infinite ∧ (h*b) • (A \ {b}) = Set.univ}.Infinite :=
  least_limit hh gap

example (gap : GapExtension 6) :
    ∃ A : Set ℕ, 0 ∈ A ∧ 1 ∈ A ∧ (6 : ℕ) • A = Set.univ ∧
      (∀ k : ℕ, k < 6 → (k • A)ᶜ.Infinite) ∧
      {b : ℕ | b ∈ A ∧ 1 < b ∧ (∀ x ∈ (4 : ℕ) • A, b+x ∉ (5 : ℕ) • (A \ {b})) ∧
        ((10 : ℕ) • (A \ {b}))ᶜ.Infinite ∧ (6*b) • (A \ {b}) = Set.univ}.Infinite :=
  least_limit (h := 6) (by decide) gap

end LeastChecks

end OrderChecks

section MomentChecks
open GrekosFour.Moments

example (u v a b : ℤ) :
    2 * (u * a + v * b) - (u + v) * (a + b) = (u - v) * (a - b) :=
  mixed_identity u v a b

example (u v : ℤ) : 2 * (u * u + v * v) - (u + v)^2 = (u - v)^2 :=
  diagonal_identity u v

example (u v a b : ℤ) (h : b < a) :
    (u + v + (2 * (u*a + v*b) - (u+v)*(a+b)) /
      Int.sqrt (2*(a*a + b*b) - (a+b)^2)) / 2 = u :=
  pivot_read u v a b h

example {u v : ℤ} (h : 2 * (u*u + v*v) - (u+v)^2 = 0) :
    u = (u+v) / 2 ∧ v = (u+v) / 2 :=
  equal_symbol h

variable {Q e s t c d : ℤ}

example (hs : 0 ≤ 1000*s ∧ 1000*s ≤ Q/10) (ht : 0 ≤ 1000*t ∧ 1000*t ≤ Q/10)
    (h : |1000*s-e-Q*c| ≤ 50) (h' : |1000*t-e-Q*d| ≤ 50) : s = t :=
  read_unique hs ht h h'

example (large : 100 < Q) (hs : 0 ≤ 1000*s ∧ 1000*s ≤ Q/10)
    (ht : 0 ≤ 1000*t ∧ 1000*t ≤ Q/10)
    (h : |1000*s-e-Q*c| ≤ 50) (h' : |1000*t-e-Q*d| ≤ 50) : s = t ∧ c = d :=
  read_unique_with_carry large hs ht h h'

variable {ι : Type*} {u v w z : ι → ℤ}

example (sums : ∀ i, u i + v i = w i + z i)
    (mixed : ∀ i j, u i*u j + v i*v j = w i*w j + z i*z j) :
    (u = w ∧ v = z) ∨ (u = z ∧ v = w) :=
  words_unique sums mixed

private def Fits (Q a t : ℤ) : Prop :=
  (0 ≤ 1000*t ∧ 1000*t ≤ Q/10) ∧ ∃ c : ℤ, |1000*t-a-Q*c| ≤ 50

example {a : ι → ℤ} {b : ι → ι → ℤ}
    (h : ∀ i, Fits Q (a i) (u i + v i)) (h' : ∀ i, Fits Q (a i) (w i + z i))
    (p : ∀ i j, Fits Q (b i j) (u i*u j + v i*v j))
    (p' : ∀ i j, Fits Q (b i j) (w i*w j + z i*z j)) :
    (u = w ∧ v = z) ∨ (u = z ∧ v = w) :=
  words_of_reads h h' p p'

end MomentChecks

section DigitChecks
open Finset

variable {L : ℕ} {Q a x y : ℤ} {d e c : ℕ → ℤ} {D : ℕ → Set ℤ} {R : ℕ → Prop}

example : (∑ j ∈ range L, (d j - e j)*Q^j) = a*Q^L ↔
    ∃ c : ℕ → ℤ, c 0 = 0 ∧ c L = a ∧ ∀ j < L, c j + d j - e j = Q*c (j+1) :=
  carries_iff

example (large : 100 < Q) (bd : ∀ j < L, |d j - e j| ≤ 30*Q)
    (init : c 0 = 0) (step : ∀ j < L, c j + d j - e j = Q*c (j+1)) :
    ∀ j ≤ L, |c j| ≤ 50 :=
  GrekosFour.carry_bound large bd init step

private def Path (Q : ℤ) (D : ℕ → Set ℤ) (e : ℕ → ℤ) (x y : ℤ) (L : ℕ) : Prop :=
  ∃ d c : ℕ → ℤ, c 0 = x ∧ c L = y ∧ (∀ j ≤ L, |c j| ≤ 50) ∧
    ∀ j < L, d j ∈ D j ∧ c j + d j - e j = Q*c (j+1)

example (large : 100 < Q) (bd : ∀ j < L, ∀ t ∈ D j, |t - e j| ≤ 30*Q) :
    (∃ d : ℕ → ℤ, (∀ j < L, d j ∈ D j) ∧
      (∑ j ∈ range L, (d j - e j)*Q^j) = a*Q^L) ↔ Path Q D e 0 a L :=
  digit_carries_iff large bd

example {j : ℕ} (large : 100 < Q) (bd : ∀ i < L, |d i - e i| ≤ 30*Q)
    (hj : j < L) (lo : 50 < |d j - e j|) (hi : |d j - e j| < Q - 50) :
    (∑ i ∈ range L, (d i - e i)*Q^i) ≠ a*Q^L :=
  guard_discrepancy large bd hj lo hi

example {j : ℕ} (large : 51000 ≤ Q) (bd : ∀ i < L, |d i - e i| ≤ 30*Q)
    (hj : j < L) (h : d j = 3*(Q/1000)) (h' : 0 ≤ e j ∧ e j ≤ 2*(Q/1000)) :
    (∑ i ∈ range L, (d i - e i)*Q^i) ≠ a*Q^L :=
  guard_triple large bd hj h h'

example {j : ℕ} (large : 51000 ≤ Q) (bd : ∀ i < L, |d i - e i| ≤ 30*Q)
    (hj : j < L) (h : 0 ≤ d j ∧ d j ≤ 6*(Q/1000)) (h' : e j = Q/2) :
    (∑ i ∈ range L, (d i - e i)*Q^i) ≠ a*Q^L :=
  guard_omission large bd hj h h'

-- A display in a true signed equation meets the moment reading hypothesis.
example {j : ℕ} {s : ℤ} (large : 100 < Q) (bd : ∀ i < L, |d i - e i| ≤ 30*Q)
    (eq : (∑ i ∈ range L, (d i - e i)*Q^i) = a*Q^L) (hj : j < L)
    (display : d j = 1000*s) (size : 0 ≤ d j ∧ d j ≤ Q/10) :
    Moments.Reading Q (e j) s := by
  obtain ⟨b, init, _, step⟩ := carries_iff.mp eq
  refine ⟨display ▸ size, b (j+1), ?_⟩
  have bound := GrekosFour.carry_bound large bd init step j hj.le
  rw [← display, ← step j hj, show d j - e j - (b j + d j - e j) = -b j by omega, abs_neg]
  exact bound

example {t b u v : ℤ} (large : 100 < Q) (ha : |a| ≤ 50) (hb : |b| ≤ 50)
    (h : a - t = Q*u) (h' : b - t = Q*v) : a = b ∧ u = v :=
  reset_unique large ha hb h h'

example {i k : ℕ} : ResetInterval R L i k ↔ i ≤ k ∧ k ≤ L ∧
    (i = 0 ∨ R (i-1)) ∧ (k = L ∨ R k) ∧ (∀ j, i ≤ j → j < k → ¬ R j) :=
  ⟨fun h => ⟨h.ordered, h.within, h.start, h.stop, h.inside⟩, by
    rintro ⟨h, h', hi, hk, inside⟩
    exact ⟨h, h', hi, hk, inside⟩⟩

example {i k : ℕ} : ResetCheck Q D e x y L i k ↔ ∃ b : ℕ → ℤ,
    (∀ j, i ≤ j → j ≤ k → |b j| ≤ 50) ∧
    (∀ j, i ≤ j → j < k → Q*b (j+1) - b j + e j ∈ D j) ∧
    (i = 0 → b i = x) ∧
    (0 < i → ∃ t : ℤ, |t| ≤ 50 ∧ t - e (i-1) = Q*b i) ∧
    (k = L → b k = y) ∧
    (k < L → ∃ t : ℤ, |t| ≤ 50 ∧ b k - e k = Q*t) :=
  Iff.rfl

example {j k : ℕ} (large : 100 < Q) (zero : D j = {0}) (lt : j < k) (le : k ≤ L)
    (left : ResetCheck Q D e x y L 0 j) (right : ResetCheck Q D e x y L (j+1) k) :
    ResetCheck Q D e x y L 0 k :=
  reset_glue large zero lt le left right

example (large : 100 < Q) (zero : ∀ j < L, R j → D j = {0}) :
    Path Q D e x y L ↔ ∀ i k, ResetInterval R L i k → ResetCheck Q D e x y L i k :=
  reset_intervals_iff large zero

example (large : 100 < Q) (zero : ∀ j < L, R j → D j = {0})
    (often : ∀ i, i + 4 ≤ L → ∃ j, i ≤ j ∧ j < i + 4 ∧ R j) :
    Path Q D e x y L ↔ ∀ i k, ResetInterval R L i k → k ≤ i+3 → ResetCheck Q D e x y L i k :=
  reset_short_iff large zero often

variable {p q r s : ℕ}

example (hp : p = 3 ∨ p = 4) (hq : q = 3 ∨ q = 4) (i : ℕ) :
    ∃ j, i ≤ j ∧ j < i+4 ∧ j % 13 < 12 ∧ j % 13 % p ≠ r ∧ j % 13 % q ≠ s :=
  period13_often hp hq r s i

example (hp : p = 3 ∨ p = 4) (hq : q = 3 ∨ q = 4) (large : 100 < Q)
    (bd : ∀ j < L, ∀ t ∈ D j, |t - e j| ≤ 30*Q)
    (zero : ∀ j < L, Period13Reset p q r s j → D j = {0}) :
    (∃ d : ℕ → ℤ, (∀ j < L, d j ∈ D j) ∧ (∑ j ∈ range L, (d j - e j)*Q^j) = a*Q^L) ↔
    ∀ i k, ResetInterval (Period13Reset p q r s) L i k → k ≤ i+3 → ResetCheck Q D e 0 a L i k :=
  period13_digits_iff hp hq large bd zero

-- Check how independent two-slot digit choices give the interval tests.
example {U V : ℕ → Set ℤ} (hp : p = 3 ∨ p = 4) (hq : q = 3 ∨ q = 4)
    (large : 100 < Q) (bd : ∀ j < L, ∀ u ∈ U j, ∀ v ∈ V j, |u+v - e j| ≤ 30*Q)
    (zero : ∀ j < L, Period13Reset p q r s j → U j = {0} ∧ V j = {0}) :
    (∃ u v : ℕ → ℤ, (∀ j < L, u j ∈ U j ∧ v j ∈ V j) ∧
      (∑ j ∈ range L, (u j + v j - e j)*Q^j) = a*Q^L) ↔
    ∀ i k, ResetInterval (Period13Reset p q r s) L i k → k ≤ i+3 →
      ResetCheck Q (fun j => U j + V j) e 0 a L i k := by
  have size : ∀ j < L, ∀ t ∈ U j + V j, |t - e j| ≤ 30*Q := by
    rintro j hj _ ⟨u, hu, v, hv, rfl⟩
    exact bd j hj u hu v hv
  have reset : ∀ j < L, Period13Reset p q r s j → U j + V j = {0} := by
    intro j hj hr
    obtain ⟨l, t⟩ := zero j hj hr
    simp [l, t]
  rw [← period13_digits_iff hp hq large size reset]
  constructor
  · rintro ⟨u, v, mem, eq⟩
    exact ⟨fun j => u j + v j, fun j hj =>
      Set.mem_add.mpr ⟨_, (mem j hj).1, _, (mem j hj).2, rfl⟩, eq⟩
  rintro ⟨t, mem, eq⟩
  have split (j : ℕ) : ∃ u v : ℤ, j < L → u ∈ U j ∧ v ∈ V j ∧ u+v = t j := by
    by_cases hj : j < L
    · obtain ⟨u, hu, v, hv, ht⟩ := Set.mem_add.mp (mem j hj)
      exact ⟨u, v, fun _ => ⟨hu, hv, ht⟩⟩
    exact ⟨0, 0, fun h => (hj h).elim⟩
  choose u v ok using split
  refine ⟨u, v, fun j hj => ⟨(ok j hj).1, (ok j hj).2.1⟩, ?_⟩
  rw [← eq]
  exact sum_congr rfl fun j hj => by rw [(ok j (mem_range.mp hj)).2.2]

end DigitChecks

section LiftChecks
open GrekosExact

variable {A : Set ℕ} {l u H a b : ℕ}
variable {ι : Type*} {s : Finset ι} {S : ι → Set ℕ} {lo hi : ι → ℕ} {j : ι}

example (bounds : A ⊆ Set.Icc l u) (left : l ∈ A) (right : u ∈ A)
    (step : ∀ x ∈ A, x < u → ∃ y ∈ A, x < y ∧ y ≤ x + H) (wide : a + H ≤ b + 1) :
    Set.Icc a b + A = Set.Icc (a + l) (b + u) :=
  LiftRange.add_interval ⟨bounds, left, right, step⟩ wide

example (ranges : ∀ i ∈ s, LiftRange (S i) (lo i) (hi i) H) (wide : a + H ≤ b + 1) :
    Set.Icc a b + (∑ i ∈ s, S i) = Set.Icc (a + ∑ i ∈ s, lo i) (b + ∑ i ∈ s, hi i) :=
  add_lift_ranges ranges wide

example (hj : j ∈ s) (full : S j = Set.Icc (lo j) (hi j)) (wide : lo j + H ≤ hi j + 1)
    (ranges : ∀ i ∈ s, i ≠ j → LiftRange (S i) (lo i) (hi i) H) :
    (∑ i ∈ s, S i) = Set.Icc (∑ i ∈ s, lo i) (∑ i ∈ s, hi i) :=
  sum_lift_ranges hj full wide ranges

example (positive : 0 < H) (order : l ≤ u) (bounds : A ⊆ Set.Icc l u)
    (grid : {x | x ∈ Set.Icc l u ∧ ∃ k : ℕ, x = l + k * H ∨ x + k * H = u} ⊆ A) :
    LiftRange A l u H :=
  LiftRange.of_grid positive order grid bounds

example (positive : 0 < H) (hj : j ∈ s) (full : S j = Set.Icc (lo j) (hi j))
    (wide : lo j + H ≤ hi j + 1)
    (slots : ∀ i ∈ s, i ≠ j → lo i ≤ hi i ∧ endpointGrid (lo i) (hi i) H ⊆ S i ∧
      S i ⊆ Set.Icc (lo i) (hi i)) :
    (∑ i ∈ s, S i) = Set.Icc (∑ i ∈ s, lo i) (∑ i ∈ s, hi i) :=
  sum_grid_lifts positive hj full wide slots

example {S : Fin 4 → Set ℕ} {lo hi : Fin 4 → ℕ} {j : Fin 4} {L n : ℕ}
    (bounds : ∀ i, S i ⊆ Set.Icc (lo i) (hi i)) (ends : ∀ i, lo i ∈ S i ∧ hi i ∈ S i)
    (cap : ∀ i, hi i ≤ L) (full : S j = Set.Icc 0 L)
    (target : (∑ i, lo i) ≤ n ∧ n ≤ ∑ i, hi i) :
    ∃ f : Fin 4 → ℕ, (∀ i, f i ∈ S i) ∧ ∑ i, f i = n :=
  lift_quadruple bounds ends cap full target

end LiftChecks

section SampleChecks
open GrekosSix

variable {b d : ℕ} {R : Type*} [DecidableEq R]

example (code : R → Fin b → Bool) (inj : Function.Injective code)
    (rows : Finset R) (few : rows.card ≤ 10) :
    ∃ probe : Fin 45 → Option (Fin b),
      Function.Injective (fun r : rows => readBits probe (code r)) :=
  separating_probes code inj rows few

example (code : R → Fin b → Bool) (inj : Function.Injective code)
    (occ : Finset (R × Fin 5)) (few : occ.card ≤ 10) (miss : ∀ r, ∃ i, (r,i) ∉ occ) :
    ∃ g : Sample b, ∀ p ∈ occ, pick g (code p.1) ≠ p.2 :=
  sample_avoids code inj occ few miss

example (b : ℕ) :
    Fintype.card ((Fin 45 → Option (Fin b)) × ((Fin 45 → Bool) → Fin 5)) =
      (b+1)^45 * 5^(2^45) :=
  sample_card b

example (room : (b+1)^45 * 5^(2^45) ≤ d) :
    ∃ schedule : ℕ → Sample b, ∀ g, ∃ j, 0 < j ∧ j ≤ d ∧ schedule j = g :=
  schedule_exists room

example (code : R → Fin b → Bool) (inj : Function.Injective code)
    (schedule : ℕ → Sample b) (all : ∀ g, ∃ j, 0 < j ∧ j ≤ d ∧ schedule j = g)
    (occ : Finset (R × Fin 5)) (few : occ.card ≤ 10) (miss : ∀ r, ∃ i, (r,i) ∉ occ) :
    ∃ j, 0 < j ∧ j ≤ d ∧ ∀ p ∈ occ, pick (schedule j) (code p.1) ≠ p.2 :=
  schedule_avoids code inj schedule all occ few miss

example (C lower : ℕ) :
    ∃ d b : ℕ, lower ≤ d ∧ C*(d+1) ≤ 2^b ∧ (b+1)^45 * 5^(2^45) ≤ d :=
  schedule_room C lower

example [Fintype R] (codes : Fintype.card R ≤ 2^b) (room : (b+1)^45 * 5^(2^45) ≤ d) :
    ∃ code : R → Fin b → Bool, Function.Injective code ∧ ∃ schedule : ℕ → Sample b,
      ∀ occ : Finset (R × Fin 5), occ.card ≤ 10 → (∀ r, ∃ i, (r,i) ∉ occ) →
      ∃ j, 0 < j ∧ j ≤ d ∧ ∀ p ∈ occ, pick (schedule j) (code p.1) ≠ p.2 :=
  selector_exists codes room

end SampleChecks

section GuardChecks
open Finset GrekosSix GrekosSix.Guard

variable {B a b : ℤ} {d : ℕ} {c u v : ℕ → ℤ}

example (eq : b + (∑ k ∈ range (d+1), (u k - v k) * B^k) = a * B^(d+1)) :
    ∃ c : ℕ → ℤ, c 0 = b ∧ c (d+1) = a ∧
      ∀ k < d+1, c k + u k - v k = B * c (k+1) :=
  carries_of_offset eq

example (large : 6000 ≤ B) (bounds : ∀ k < d+1, |u k - v k| ≤ 10 * (B + 501) + 5500)
    (start : |c 0| < 10) (step : ∀ k < d+1, c k + u k - v k = B * c (k+1)) :
    ∀ k ≤ d+1, |c k| ≤ 12 :=
  Guard.carry_bound large bounds start step

example (large : 6000 ≤ B) (small : |b| < 10)
    (bounds : ∀ k < d+1, |u k - v k| ≤ 10 * (B + 501) + 5500)
    {j : ℕ} (hj : j ≤ d) (lo : 500 ≤ u j - v j) (hi : u j - v j ≤ 5500) :
    b + (∑ k ∈ range (d+1), (u k - v k) * B^k) ≠ a * B^(d+1) :=
  Guard.guard_discrepancy large small bounds hj lo hi

example (j μ e t : ℤ) (r : ℕ → ℤ) :
    coefficient B d j μ e t r = (j * 1000000 + t) * B^(d+1) +
      ∑ k ∈ range (d+1), ((if k = 0 then e else -(100 * μ)) + r k) * B^k :=
  expansion B d j μ e t r

example : K B d = 500 * 1000000 * B^(d+1) +
    ∑ k ∈ range (d+1), Guard.digit 55 0 (fun _ => 0) k * B^k :=
  target_expansion B d

variable {ι : Type*} {s : Finset ι} {P N : ℤ} {μ e low : ι → ℤ} {r : ι → ℕ → ℤ}

example {w : ι → ℤ} {k : ℤ} (size : s.card ≤ 10)
    (pos : 0 < P) (rep : ∀ i ∈ s, 0 ≤ low i ∧ low i < P) (target : 0 ≤ N ∧ N < P)
    (eq : (∑ i ∈ s, (low i + w i * P)) = N + k * P) :
    let b := ((∑ i ∈ s, low i) - N) / P
    b + (∑ i ∈ s, w i) = k ∧ 0 ≤ b ∧ b < 10 :=
  initial_carry size pos rep target eq

example (large : 6000 ≤ B) (size : s.card ≤ 10)
    (lam : ∀ i ∈ s, 0 ≤ μ i ∧ μ i ≤ 5) (err : ∀ i ∈ s, |e i| ≤ 1)
    (rad : ∀ i ∈ s, ∀ k ≤ d, |r i k| < B)
    (skip : ∃ k, 0 < k ∧ k ≤ d ∧ ∀ i ∈ s, r i k = 0)
    (small : |b| < 10) (j t : ι → ℤ) :
    b + (∑ i ∈ s, coefficient B d (j i) (μ i) (e i) (t i) (r i)) ≠ K B d :=
  coefficient_exclusion large size lam err rad skip small j t

example (large : 6000 ≤ B) (size : s.card ≤ 10)
    (pos : 0 < P) (rep : ∀ i ∈ s, 0 ≤ low i ∧ low i < P) (target : 0 ≤ N ∧ N < P)
    (lam : ∀ i ∈ s, 0 ≤ μ i ∧ μ i ≤ 5) (err : ∀ i ∈ s, |e i| ≤ 1)
    (rad : ∀ i ∈ s, ∀ k ≤ d, |r i k| < B)
    (skip : ∃ k, 0 < k ∧ k ≤ d ∧ ∀ i ∈ s, r i k = 0) (j t : ι → ℤ) :
    (∑ i ∈ s, (low i + coefficient B d (j i) (μ i) (e i) (t i) (r i) * P)) ≠
      N + K B d * P :=
  gap_exclusion large size pos rep target lam err rad skip j t

example {R : Type*} [Fintype R] {bits : ℕ} (large : 6000 ≤ B)
    (codes : Fintype.card R ≤ 2^bits) (room : (bits+1)^45 * 5^(2^45) ≤ d) :
    ∃ code : R → Fin bits → Bool, Function.Injective code ∧
    ∃ schedule : ℕ → Sample bits,
    ∀ {ι : Type*} (s : Finset ι) (label : ι → Option (R × Fin 5))
      (P N : ℤ) (low j μ e t : ι → ℤ) (r : ι → ℕ → ℤ),
      s.card ≤ 10 → 0 < P → (∀ i ∈ s, 0 ≤ low i ∧ low i < P) → 0 ≤ N ∧ N < P →
      (∀ i ∈ s, 0 ≤ μ i ∧ μ i ≤ 5) → (∀ i ∈ s, |e i| ≤ 1) →
      (∀ i ∈ s, ∀ k ≤ d, |r i k| < B) →
      (∀ a, ∃ slot, ∀ i ∈ s, label i ≠ some (a, slot)) →
      (∀ i ∈ s, ∀ k, 0 < k → k ≤ d → r i k ≠ 0 →
        ∃ a, label i = some (a, pick (schedule k) (code a))) →
      (∑ i ∈ s, (low i + coefficient B d (j i) (μ i) (e i) (t i) (r i) * P)) ≠
        N + K B d * P :=
  scheduled_exclusion large codes room

-- Expand both the signed coefficients and the target at the construction's radix.
example {ι : Type*} (s : Finset ι) (size : s.card ≤ 10) (d : ℕ)
    (P N : ℤ) (low j μ e t : ι → ℤ) (r : ι → ℕ → ℤ) (pos : 0 < P)
    (rep : ∀ i ∈ s, 0 ≤ low i ∧ low i < P) (target : 0 ≤ N ∧ N < P)
    (lam : ∀ i ∈ s, 0 ≤ μ i ∧ μ i ≤ 5) (err : ∀ i ∈ s, |e i| ≤ 1)
    (rad : ∀ i ∈ s, ∀ k ≤ d, |r i k| < 1048576)
    (skip : ∃ k, 0 < k ∧ k ≤ d ∧ ∀ i ∈ s, r i k = 0) :
    (∑ i ∈ s, (low i +
      (j i * (1000000 * 1048576^(d+1)) - μ i * (100 * ∑ k ∈ range d, 1048576^(k+1))
        + e i + t i * 1048576^(d+1) + ∑ k ∈ range (d+1), r i k * 1048576^k) * P)) ≠
      N + (5 * (100 * (1000000 * 1048576^(d+1)))
        - 55 * (100 * ∑ k ∈ range d, 1048576^(k+1))) * P :=
  gap_exclusion (B := 1048576) (by decide) size pos rep target lam err rad skip j t

end GuardChecks

section TailChecks
open GrekosExact Finset

variable {h q T Z M c n k L b : ℕ} {F Q : Finset ℕ} {s : Stage h}

example : n ∈ k • F ↔ n ∈ k • (F : Set ℕ) :=
  Tail.sum_mem

example (hc : c < T) :
    restore F Q q T \ {c} = restore (F.erase c) Q q T :=
  Tail.erased hc

example (mem : n ∈ k • restore F Q q T) :
    ∃ y ∈ k • (residues q F ∪ Q), y ≡ n [MOD q] :=
  Tail.project mem

example {A : Set ℕ} (mem : n ∈ (k+1) • A) (big : (k+1)*M < n) :
    ∃ x ∈ A, M < x ∧ ∃ y ∈ k • A, x+y = n :=
  Tail.large_term mem big

example (low : n < T) : n ∈ k • restore F Q q T ↔ n ∈ k • F :=
  Tail.before low

example (hh : 3 ≤ h) (hc : c < T)
    (guard : Disjoint
      (({c % q} + (h-2) • (F.image (· % q) ∪ Q)).image (· % q))
      (((((F.erase c).filter (M < ·)).image (· % q) ∪ Q) +
        (h-2) • ((F.erase c).image (· % q) ∪ Q)).image (· % q)))
    (left : n ∈ (h-2) • restore F Q q T)
    (right : c+n ∈ (h-1) • (restore F Q q T \ {c})) :
    c+n ≤ (h-1)*M :=
  TailGuard.bound guard hh hc left right

example (guard : TailGuard h q M c F Q) (hh : 3 ≤ h) (hc : c < T)
    (small : (h-1)*M < T) (finite : Disjoint ({c} + (h-2) • F) ((h-1) • F.erase c)) :
    Protected h {x | x ∈ F ∨ T ≤ x ∧ x % q ∈ Q} c :=
  guard.protect hh hc small finite

example (seeds : ∀ y ∈ range q, ∃ n ∈ h • (F.filter fun x => x % q ∈ Q), n ≤ Z ∧ n % q = y)
    (pos : 0 < q) (zero : 0 ∈ Q) :
    Ordinary {x | x % q ∈ Q} (h+1) q :=
  TailSeeds.ordinary seeds pos zero

example (seeds : TailSeeds h q Z F Q) (pos : 0 < q) (zero : 0 ∈ Q) (below : F ⊆ range T) :
    OrdinaryTail h (restore F Q q T) T :=
  seeds.periodic pos zero below

example (seeds : TailSeeds h q Z F Q) (pos : 0 < q) (hh : 1 ≤ h)
    (cover : range (T+Z) ⊆ h • F) : h • restore F Q q T = Set.univ :=
  seeds.full pos hh cover

example (cert : TailData s b) (hh : 3 ≤ h) (hb : b ∈ s.C)
    (protect : ∀ c ∈ s.C, Protected h (restore cert.F cert.Q cert.q cert.T) c) :
    ∃ t : Stage h, s.Agrees t ∧ t.C = s.C ∧ t.R = cert.T ∧
      t.A = restore cert.F cert.Q cert.q cert.T ∧
      cert.N ∉ (2*h-2) • (t.A \ {b}) :=
  cert.extend hh hb protect

example (cert : TailCertificate s b) (hh : 3 ≤ h) (hb : b ∈ s.C) :
    ∃ t : Stage h, s.Agrees t ∧ t.C = s.C ∧ t.R = cert.T ∧
      t.A = restore cert.F cert.Q cert.q cert.T ∧
      cert.N ∉ (2*h-2) • (t.A \ {b}) :=
  cert.extend hh hb

example (hh : 3 ≤ h) (make : ∀ s : Stage h, ∀ b ∈ s.C, Nonempty (TailCertificate s b)) :
    GapExtension h :=
  gap_of_tail_certificates hh make

example (pos : 0 < q) (reduced : Q ⊆ range q) (T : ℕ)
    (mem : n ∈ (Q + k • (F.image (· % q) ∪ Q)).image (· % q)) :
    ∃ L : ℕ, ∀ y ≥ L, y % q = n → y ∈ (k+1) • restore F Q q T :=
  withTail_eventually pos reduced T mem

example : Protected h (F : Set ℕ) c ↔
    Disjoint ({c} + (h-2) • F) ((h-1) • F.erase c) :=
  protected_finset_iff

example (hh : 3 ≤ h) (hc : c < T) (pos : 0 < q)
    (below : F ⊆ range T) (reduced : Q ⊆ range q) :
    Protected h (restore F Q q T) c ↔
    let D := (range ((h-1)*T+1)).filter fun x => x ∈ F ∨ T ≤ x ∧ x % q ∈ Q
    Disjoint ({c} + (h-2) • D) ((h-1) • D.erase c) ∧
      Disjoint (({c % q} + withTail (h-3) q F Q).image (· % q))
        (withTail (h-2) q (F.erase c) Q) :=
  protected_restore_iff hh hc pos below reduced

example {S : Set ℕ} (hh : 2 ≤ h)
    (small : ∃ m ∈ h • S, m ≤ Z ∧ m ≡ n [MOD q])
    (sub : S ⊆ F) (lift : ∀ x ∈ S, ∀ k : ℕ, q ∣ k → x+k < T → x+k ∈ F)
    (multiple : q ∣ L) (wide : Z ≤ L) (fit : Z+L < T) (lo : T ≤ n) (hi : n < T+Z) :
    n ∈ h • F :=
  cover_strip hh small sub lift multiple wide fit lo hi

example (hh : 3 ≤ h) {t : Stage h} (same : s.Agrees t) (marks : t.C = s.C)
    (fresh : s.R < n) (early : n ≤ t.R) (gap : n ∉ (2*h-2) • (t.A \ {b})) :
    Nonempty (ExactCertificate s b) :=
  exact_certificate_of_stage hh same marks fresh early gap

example (hh : 3 ≤ h) (hb : b ∈ s.C) :
    (∃ t : Stage h, s.Agrees t ∧ t.C = s.C ∧
      ∃ N > s.R, N ≤ t.R ∧ N ∉ (2*h-2) • (t.A \ {b})) ↔ Nonempty (ExactCertificate s b) :=
  gap_at_iff hh hb

example (hh : 3 ≤ h) :
    GapExtension h ↔ ∀ s : Stage h, ∀ b ∈ s.C, Nonempty (ExactCertificate s b) :=
  gap_extension_iff hh

-- Expand all fields of the exact certificate, including the strip above T.
example (hh : 3 ≤ h) :
    GapExtension h ↔ ∀ s : Stage h, ∀ b ∈ s.C,
    ∃ (F Q : Finset ℕ) (q T Z N : ℕ),
      0 < q ∧ 0 ∈ Q ∧ Q ⊆ range q ∧ F ⊆ range T ∧
      (∀ x ≤ s.R, x ∈ s.A ↔ x ∈ F) ∧ s.R < N ∧ N < T ∧ N ∉ (2*h-2) • (F.erase b) ∧
      range (T+Z) ⊆ h • F ∧
      (∀ y ∈ range q, ∃ n ∈ h • (F.filter fun x => x % q ∈ Q), n ≤ Z ∧ n % q = y) ∧
      ∀ c ∈ s.C, TailTest h q T c F Q := by
  rw [gap_extension_iff hh]
  constructor
  · intro make s b hb
    obtain ⟨w⟩ := make s b hb
    exact ⟨w.F, w.Q, w.q, w.T, w.Z, w.N, w.pos, w.zero, w.reduced, w.below, w.keep,
      w.fresh, w.early, w.gap, w.cover, w.seeds, w.test⟩
  intro make s b hb
  obtain ⟨F, Q, q, T, Z, N, pos, zero, red, low, keep, fresh, early, gap, cover, seeds, test⟩ :=
    make s b hb
  exact ⟨⟨F, Q, q, T, Z, N, pos, zero, red, low, keep, fresh, early, gap, cover, seeds⟩, test⟩

-- A single residue can seed a period of length one.
example : TailSeeds 3 1 0 {0} {0} := by
  unfold TailSeeds
  decide

-- The avoiding and marked residue classes are disjoint.
example : Protected 3 (restore {0,1,3} {0} 11 4) 3 := by
  apply (protected_restore_iff (by decide) (by decide) (by decide) (by decide) (by decide)).mpr
  unfold TailTest
  decide

-- Through eight, direct checks alone miss the collision 3+11 = 7+7.
example : Disjoint ({3} + (1 : ℕ) • ({0,1,3,7} : Finset ℕ))
    ((2 : ℕ) • ({0,1,7} : Finset ℕ)) := by decide

example : ¬ Protected 3 (restore {0,1,3} {0,7} 11 4) 3 := by
  rw [protected_restore_iff (by decide) (by decide) (by decide) (by decide) (by decide)]
  unfold TailTest
  decide

end TailChecks

section BinaryChecks
open GrekosBinary
variable {ι : Type*} {U V : Multiset (ι → Bool)} {S : Finset ι}
    {f : Finset ι → ℕ} {k n : ℕ}

-- The measurements and restrictions retain repeated words. The local
-- premise queries degree at most k, including on a larger window.
example : reading U S = (U.filter fun w => ∀ i ∈ S, w i = true).card := rfl

example : project U S = U.map (fun w (i : S) => w i) := rfl

example : Fits f k S U ↔
    ∀ T ⊆ S, T.card ≤ k → (U.filter fun w => ∀ i ∈ T, w i = true).card = f T :=
  Iff.rfl

example : reading U ∅ = U.card := reading_empty U

example (size : U.card ≤ k)
    (agree : ∀ T : Finset ι, T.card ≤ k → reading U T = reading V T) :
    U = V :=
  GrekosBinary.unique size agree

example (size : U.card ≤ k)
    (agree : ∀ T ⊆ S, T.card ≤ k → reading U T = reading V T) :
    project U S = project V S :=
  project_unique size agree

example (size : f ∅ ≤ k)
    (loc : ∀ S : Finset ι, S.card ≤ (if k ≤ 1 then k else k+1) →
      ∃ U, Fits f k S U) :
    ∃ W, ∀ T : Finset ι, T.card ≤ k → reading W T = f T :=
  glue_small size loc

example (kn : k ≤ n) (size : f ∅ ≤ k)
    (loc : ∀ S : Finset ι, S.card ≤ n+k-1 → ∃ U, Fits f k S U) :
    ∃ W, W.card = f ∅ ∧
      (∀ T : Finset ι, T.card ≤ k → reading W T = f T) ∧
      ∀ S : Finset ι, ∀ U, Fits f k S U → project W S = project U S :=
  glue kn size loc

end BinaryChecks

section ScheduleChecks
open Finset GrekosSchedule

variable {B m L : ℕ} {slots : Finset (ℕ × ℕ)}

example {u v : ℕ} (hu : u < m) (hv : v < m+1) (block : ℕ) :
    let B := m*(m+1)
    ∃ j, block*(B+1) ≤ j ∧ j < block*(B+1)+B ∧
      j % (B+1) % m = u ∧ j % (B+1) % (m+1) = v :=
  middle_pair hu hv block

example {u : ℕ} (hu : u < m) (block : ℕ) :
    ∃ j, block*(m+1) ≤ j ∧ j < block*(m+1)+m ∧ j % (m+1) % m = u :=
  upper_slot hu block

example (wide : m ≤ B) (few : slots.card < m)
    (sizes : ∀ p ∈ slots, m ≤ p.1 ∧ p.1 ∣ B) (i : ℕ) :
    ∃ j, i ≤ j ∧ j < i+(m+1) ∧ j % (B+1) < B ∧ ∀ p ∈ slots, j % (B+1) % p.1 ≠ p.2 :=
  reset_often wide few sizes i

example (few : slots.card < m) (sizes : ∀ p ∈ slots, p.1 = m ∨ p.1 = m+1) (i : ℕ) :
    ∃ j, i ≤ j ∧ j < i+(m+1) ∧ Reset (m*(m+1)) slots j :=
  middle_often few sizes i

example (few : slots.card < m) (sizes : ∀ p ∈ slots, p.1 = m) (i : ℕ) :
    ∃ j, i ≤ j ∧ j < i+(m+1) ∧ Reset m slots j :=
  upper_often few sizes i

example {i k : ℕ} (often : ∀ a, ∃ j, a ≤ j ∧ j < a+(m+1) ∧ Reset B slots j)
    (seg : ResetInterval (Reset B slots) L i k) : k ≤ i+m :=
  interval_bound often seg

-- At h = 4 one special digit and two blocked offsets show why four are needed.
example : (∀ j ∈ range 3, ¬Reset 12 {(3,0),(4,1)} (12+j)) ∧ Reset 12 {(3,0),(4,1)} 15 := by
  unfold Reset
  decide

variable {R C : Type*} {b w : ℕ} {width : R → ℕ} {versioned : R → Bool}
  {occ : Finset (Occurrence R b)} {fixed : (r : R) → Option (Fin (width r))}

example (words : Finset (Bits b)) (few : words.card ≤ 2*m) :
    ∃ p : Fin ((2*m).choose 2) → Option (Fin b),
      ∀ x ∈ words, ∀ y ∈ words, sampled p x = sampled p y → x = y :=
  separating_sample words few

example (g : Guard m b width) {r : R} (off : versioned r = false)
    (x y : Bits b) (i j : ℕ) :
    GrekosSchedule.choice versioned g (r, x, i) = GrekosSchedule.choice versioned g (r, y, j) :=
  unversioned g off x y i j

example (few : occ.card ≤ 2*m) (miss : Incomplete versioned width occ)
    (compat : Compatible fixed occ) :
    ∃ g : Guard m b width, (∀ r i, fixed r = some i → ∀ key, g.2 r key = i) ∧
      ∀ a ∈ occ, GrekosSchedule.choice versioned g a ≠ a.2.2 :=
  guard_avoids few miss compat

example (few : occ.card ≤ 2*m) :
    (∃ g : Guard m b width, Works versioned fixed occ g) ↔
      (∀ r, ∀ id : Bits b, ∃ i : Fin (width r),
        ∀ a ∈ occ, a.1 = r → identifier versioned a = id → i.val ≠ a.2.2) ∧
      (∀ r i, fixed r = some i → ∀ a ∈ occ, a.1 = r → i.val ≠ a.2.2) :=
  guard_iff few

example [Fintype R] [DecidableEq R] :
    Fintype.card (Guard m b width) =
      (b+1)^((2*m).choose 2) * ∏ r, (width r)^(2^((2*m).choose 2)) :=
  guard_card m b width

example [DecidableEq R] (labels : Finset (R × ℕ)) (short : ∀ r, labels.card < width r) :
    ∃ take : (r : R) → Fin (width r),
      ∀ r, (r, (take r).val) ∉ labels ∧ ∀ i < (take r).val, (r,i) ∈ labels :=
  least_missing labels short

example [DecidableEq R] (few : occ.card ≤ 2*m)
    (miss : Incomplete versioned width occ) (labels : Finset (R × ℕ))
    (short : ∀ r, labels.card < width r) (apart : ∀ a ∈ occ, a.1 ∉ labels.image Prod.fst) :
    ∃ g : Guard m b width, (∀ a ∈ occ, GrekosSchedule.choice versioned g a ≠ a.2.2) ∧
      ∀ r ∈ labels.image Prod.fst, ∃ i : Fin (width r), (r,i.val) ∉ labels ∧ ∀ s, g.2 r s = i :=
  coarse_guard few miss labels short apart

example [Fintype C] (degree : C → ℕ) :
    Fintype.card (Reading w degree) = ∑ c, ∑ k : Fin (degree c), w^(k.val+1) :=
  reading_card w degree

example [Fintype R] [DecidableEq R] [Fintype C] (degree : C → ℕ)
    (positive : ∀ r, 0 < width r) :
    (∃ s : ℕ → Guard m b width ⊕ Reading w degree,
      ∀ a, ∃ j < L, j % (B+1) = B ∧ s j = a) ↔
      ((b+1)^(budget m) * (∏ r, (width r)^(2^(budget m))) +
        (∑ c, ∑ k : Fin (degree c), w^(k.val+1))) * (B+1) ≤ L :=
  schedule_iff degree positive

example [DecidableEq R] {degree : C → ℕ}
    {s : ℕ → Guard m b width ⊕ Reading w degree} (run : Runs B L s)
    (xs : List (Occurrence R b)) (few : xs.length ≤ 2*m)
    (miss : Incomplete versioned width xs.toFinset) (compat : Compatible fixed xs.toFinset) :
    ∃ j < L, j % (B+1) = B ∧ ∃ g, s j = Sum.inl g ∧
      (∀ r i, fixed r = some i → ∀ key, g.2 r key = i) ∧
      ∀ a ∈ xs, GrekosSchedule.choice versioned g a ≠ a.2.2 :=
  scheduled_guard run xs few miss compat

example {degree : C → ℕ} {s : ℕ → Guard m b width ⊕ Reading w degree}
    (run : Runs B L s) (c : C) (k : Fin (degree c)) (indices : Fin (k.val+1) → Fin w) :
    ∃ j < L, j % (B+1) = B ∧ s j = Sum.inr ⟨c, k, indices⟩ :=
  scheduled_reading run c k indices

example [Fintype R] [DecidableEq R] [Fintype C]
    (degree : C → ℕ) (m B I E : ℕ) (positive : ∀ r, 0 < width r)
    (bounded : ∀ c, degree c ≤ m-1) :
    ∃ W : ℕ, ∀ x ≥ W, ∀ b ≤ x^I, ∀ w ≤ x^E,
      ∃ s : ℕ → Guard m b width ⊕ Reading w degree, Runs B (2^x) s :=
  schedule_eventually width degree m B I E positive bounded

end ScheduleChecks

section CarryWindowChecks
open Finset GrekosGuard

variable {p h L i k w : ℕ} {Q b a T : ℤ} {R : ℕ → Prop}
  {c d e : ℕ → ℤ} {finish : ℤ → Prop} {Digit : ℕ → Set ℤ}
  {lo hi : ℕ → Fin p → ℤ}

example : Window Q b Digit e finish L i k ↔
    ∃ path : ℕ → ℤ, (∀ n, i ≤ n → n ≤ k → |path n| ≤ b) ∧
      (∀ n, i ≤ n → n < k → Q * path (n+1) - path n + e n ∈ Digit n) ∧
      (i = 0 → path 0 = 0) ∧ (k = L → finish (path L)) :=
  Iff.rfl

example (le : i ≤ k) : Window Q b Digit e finish L i k ↔
    ∃ path : Fin (k-i+1) → ↥(Finset.Icc (-b) b),
      (∀ r : Fin (k-i), Q * (path r.succ).val - (path r.castSucc).val + e (i+r.val)
        ∈ Digit (i+r.val)) ∧
      (i = 0 → (path 0).val = 0) ∧ (k = L → finish (path (Fin.last (k-i))).val) :=
  finite_window_iff le

example {D : ℕ → Set ℤ} {f : ℕ → ℤ} (ok : Window Q b Digit e finish L i k)
    (incl : ∀ n, i ≤ n → n < k → Digit n ⊆ D n)
    (same : ∀ n, i ≤ n → n < k → e n = f n) :
    Window Q b D f finish L i k :=
  window_mono ok incl same

example {x y u v z t : ℤ} (big : 2*b < Q) (hx : |x| ≤ b) (hy : |y| ≤ b)
    (left : Q*u-x+t = z) (right : Q*v-y+t = z) : x = y ∧ u = v :=
  GrekosGuard.reset_unique big hx hy left right

example (big : 2*b < Q) (fixed : ∀ j < L, R j → ∃ z, Digit j = {z}) :
    Window Q b Digit e finish L 0 L ↔ ∀ i k, GrekosFour.ResetInterval R L i k →
      Window Q b Digit e finish L (i-1) (min (k+1) L) :=
  GrekosGuard.reset_intervals_iff big fixed

example (big : 2*b < Q) (fixed : ∀ j < L, R j → ∃ z, Digit j = {z})
    (gap : ∀ i, i+w ≤ L → ∃ j, i ≤ j ∧ j < i+w ∧ R j) :
    Window Q b Digit e finish L 0 L ↔ ∀ i k, i ≤ k → k ≤ L → k ≤ i+w+1 →
      Window Q b Digit e finish L i k :=
  windows_iff big fixed gap

example (pos : 0 < Q) (nonneg : 0 ≤ b) (bd : ∀ j < L, |d j - e j| ≤ b*(Q-1))
    (start : c 0 = 0) (step : ∀ j < L, c j + d j - e j = Q * c (j+1)) :
    ∀ j ≤ L, |c j| ≤ b :=
  GrekosGuard.carry_bound pos nonneg bd start step

example (pos : 0 < Q) (nonneg : 0 ≤ b)
    (bd : ∀ j < L, ∀ z ∈ Digit j, |z - e j| ≤ b*(Q-1)) :
    (∃ d : ℕ → ℤ, (∀ j < L, d j ∈ Digit j) ∧ ∃ u, finish u ∧
      (∑ j ∈ range L, (d j - e j) * Q^j) = u * Q^L) ↔
      Window Q b Digit e finish L 0 L :=
  digits_iff pos nonneg bd

example (nb : 0 ≤ b) (big : 2*b < Q)
    (bd : ∀ j < L, ∀ z ∈ Digit j, |z - e j| ≤ b*(Q-1))
    (fixed : ∀ j < L, R j → ∃ z, Digit j = {z})
    (gap : ∀ i, i+w ≤ L → ∃ j, i ≤ j ∧ j < i+w ∧ R j) :
    (∃ d : ℕ → ℤ, (∀ j < L, d j ∈ Digit j) ∧
      (∑ j ∈ range L, (d j - e j) * Q^j) ≡ a * Q^L [ZMOD T * Q^L]) ↔
      ∀ i k, i ≤ k → k ≤ L → k ≤ i+w+1 →
        Window Q b Digit e (fun u => u ≡ a [ZMOD T]) L i k :=
  modEq_windows_iff nb big bd fixed gap

example (nb : 0 ≤ b) (big : 2*b < Q)
    (bd : ∀ j < L, ∀ z ∈ Digit j, |z - e j| ≤ b*(Q-1))
    (fixed : ∀ j < L, R j → ∃ z, Digit j = {z})
    (gap : ∀ i, i+w ≤ L → ∃ j, i ≤ j ∧ j < i+w ∧ R j) :
    (∃ d : ℕ → ℤ, (∀ j < L, d j ∈ Digit j) ∧
      (∑ j ∈ range L, (d j - e j) * Q^j) = a * Q^L) ↔
      ∀ i k, i ≤ k → k ≤ L → k ≤ i+w+1 → Window Q b Digit e (fun u => u = a) L i k :=
  exact_windows_iff nb big bd fixed gap

example {l u : Fin p → ℤ} {z : ℤ} (ord : ∀ r, l r ≤ u r) :
    z ∈ Set.Icc (∑ r, l r) (∑ r, u r) ↔
      ∃ x : Fin p → ℤ, (∀ r, x r ∈ Set.Icc (l r) (u r)) ∧ ∑ r, x r = z :=
  sum_intervals_iff ord

variable (few : p+1 ≤ h) (big : 200*(h : ℤ) < Q)
  (ord : ∀ j < L, ∀ r, lo j r ≤ hi j r)
  (bd : ∀ j < L, ∀ r, -(2*Q) ≤ lo j r ∧ hi j r ≤ 2*Q)
  (target : ∀ j < L, |e j| ≤ 2*Q)

include few big ord bd target

example (fixed : ∀ j < L, R j → ∀ r, lo j r = hi j r)
    (gap : ∀ i, i+w ≤ L → ∃ j, i ≤ j ∧ j < i+w ∧ R j) :
    (∃ x : ℕ → Fin p → ℤ, (∀ j < L, ∀ r, x j r ∈ Set.Icc (lo j r) (hi j r)) ∧
      (∑ j ∈ range L, ((∑ r, x j r) - e j) * Q^j) ≡ a * Q^L [ZMOD T * Q^L]) ↔
      ∀ i k, i ≤ k → k ≤ L → k ≤ i+w+1 →
        Window Q (100*h) (fun j => Set.Icc (∑ r, lo j r) (∑ r, hi j r)) e
          (fun u => u ≡ a [ZMOD T]) L i k :=
  candidate_iff few big ord bd target fixed gap

-- Use the simultaneous reset schedules directly at both scales.
variable {m : ℕ} {occ : Finset (ℕ × ℕ)}

example (card : occ.card < m) (sizes : ∀ t ∈ occ, t.1 = m ∨ t.1 = m+1)
    (fixed : ∀ j < L, GrekosSchedule.Reset (m*(m+1)) occ j → ∀ r, lo j r = hi j r) :
    (∃ x : ℕ → Fin p → ℤ, (∀ j < L, ∀ r, x j r ∈ Set.Icc (lo j r) (hi j r)) ∧
      (∑ j ∈ range L, ((∑ r, x j r) - e j) * Q^j) ≡ a * Q^L [ZMOD T * Q^L]) ↔
      ∀ i k, i ≤ k → k ≤ L → k ≤ i+(m+1)+1 →
        Window Q (100*h) (totals lo hi) e (fun u => u ≡ a [ZMOD T]) L i k :=
  candidate_iff few big ord bd target fixed
    (fun i _ => GrekosSchedule.middle_often card sizes i)

example (card : occ.card < m) (sizes : ∀ t ∈ occ, t.1 = m)
    (fixed : ∀ j < L, GrekosSchedule.Reset m occ j → ∀ r, lo j r = hi j r) :
    (∃ x : ℕ → Fin p → ℤ, (∀ j < L, ∀ r, x j r ∈ Set.Icc (lo j r) (hi j r)) ∧
      (∑ j ∈ range L, ((∑ r, x j r) - e j) * Q^j) = a * Q^L) ↔
      ∀ i k, i ≤ k → k ≤ L → k ≤ i+(m+1)+1 →
        Window Q (100*h) (totals lo hi) e (fun u => u = a) L i k := by
  simpa only [zero_mul, Int.ModEq, Int.emod_zero] using
    candidate_iff (a := a) (T := 0) few big ord bd target fixed
      (fun i _ => GrekosSchedule.upper_often card sizes i)

end CarryWindowChecks

section VerifyAssignmentChecks
open GrekosVerify
variable {α β G : Type*} {k : ℕ}

example (x : Fin k → α) : bag x = (List.ofFn x : Multiset α) := rfl

example {f : α → β} {U : Multiset α} {h : Fin k → β}
    (matchHeaders : U.map f = bag h) :
    ∃ x : Fin k → α, bag x = U ∧ f ∘ x = h :=
  assign matchHeaders

example (x : Fin k → α) (σ : Equiv.Perm (Fin k)) :
    bag (x ∘ σ) = bag x :=
  bag_perm x σ

example {x y : Fin k → α} {f : α → β} {h : Fin k → β}
    (same : bag x = bag y) (left : f ∘ x = h) (right : f ∘ y = h) :
    ∃ σ : Equiv.Perm (Fin k), h ∘ σ = h ∧ x ∘ σ = y :=
  reassign same left right

example (check : β → α → Prop) (h : Fin k → β) (x : Fin k → α)
    (σ : Equiv.Perm (Fin k)) (preserve : h ∘ σ = h) :
    (∀ i, check (h i) ((x ∘ σ) i)) ↔ ∀ i, check (h i) (x i) :=
  check_perm check h x σ preserve

variable [AddCommMonoid G]

example (allowed : β → α → Set G) (h : Fin k → β) (x : Fin k → α) :
    totals allowed h x =
      {s | ∃ z : Fin k → G, (∀ i, z i ∈ allowed (h i) (x i)) ∧ ∑ i, z i = s} :=
  rfl

example (allowed : β → α → Set G) (h : Fin k → β) (x : Fin k → α)
    (σ : Equiv.Perm (Fin k)) (preserve : h ∘ σ = h) :
    totals allowed h (x ∘ σ) = totals allowed h x :=
  totals_perm allowed h x σ preserve

example {D Q : Type*} (target : (D → G) → Prop)
    (allowed : D → β → α → Set G) (h : Fin k → β) (x : Fin k → α)
    (query : Q → D → Fin k → Set G)
    (enlarge : ∀ q d i, allowed d (h i) (x i) ⊆ query q d i)
    (sharp : ∃ q, ∀ d i, query q d i = allowed d (h i) (x i)) :
    (∃ z : D → G, target z ∧ ∀ d, z d ∈ totals (allowed d) h x) ↔
      ∀ q, ∃ z : D → G, target z ∧ ∀ d,
        ∃ u : Fin k → G, (∀ i, u i ∈ query q d i) ∧ ∑ i, u i = z d :=
  interval_probes target allowed h x query enlarge sharp

end VerifyAssignmentChecks

section VerifyChecks
open GrekosBinary GrekosVerify
variable {ι : Type*} {k b : ℕ} {H : Finset ι} {h : Fin k → H → Bool}
    {f : Finset ι → ℕ} {V : Tests ι k}

example (S : Finset ι) (U : Multiset (S → Bool)) :
    Measured f k S U ↔ ∀ (T : Finset ι) (sub : T ⊆ S), T.card ≤ k →
      (U.filter fun w => ∀ i ∈ T.attach, w ⟨i, sub i.property⟩ = true).card = f T :=
  Iff.rfl

example {x : Fin k → ι → Bool}
    (reads : ∀ T : Finset ι, T.card ≤ k → reading (bag x) T = f T) (S : Finset ι) :
    Measured f k S (bag (bits S ∘ x)) :=
  measured_bits reads S

example {h : Fin k → H → Bool} (empty : f ∅ = k)
    (small : ∀ S : Finset ι, S.card ≤ 2*k-1 → ∃ U, Measured f k S U)
    (head : Measured f k H (bag h)) :
    ∃ x : Fin k → ι → Bool, bits H ∘ x = h ∧
      (∀ T : Finset ι, T.card ≤ k → reading (bag x) T = f T) ∧
      ∀ (S : Finset ι) (inside : H ⊆ S) (y : Fin k → S → Bool),
        Measured f k S (bag y) → narrow inside ∘ y = h →
        ∃ σ : Equiv.Perm (Fin k), h ∘ σ = h ∧ (bits S ∘ x) ∘ σ = y :=
  reconstruct empty small head

example {s Q b p d e c c' : ℤ} {r r' : ℕ}
    (gap : 2*b < s) (room : s*p + 2*b < Q)
    (cap : (r : ℤ) ≤ p) (cap' : (r' : ℤ) ≤ p)
    (left : |s*r+d-e-Q*c| ≤ b) (right : |s*r'+d-e-Q*c'| ≤ b) :
    r = r' ∧ c = c' :=
  reading_unique gap room cap cap' left right

-- The spacing and carry bounds used for the monomial digits.
example {h Q p d e c c' : ℤ} {r r' : ℕ}
    (positive : 0 < h) (many : 1 ≤ p) (large : 10000*h*p < Q)
    (cap : (r : ℤ) ≤ p) (cap' : (r' : ℤ) ≤ p)
    (left : |1000*h*r+d-e-Q*c| ≤ 100*h) (right : |1000*h*r'+d-e-Q*c'| ≤ 100*h) :
    r = r' ∧ c = c' := by
  apply reading_unique (s := 1000*h) (b := 100*h) _ _ cap cap' left right
  · omega
  · have step := Int.mul_le_mul_of_nonneg_left many positive.le
    rw [Int.mul_one] at step
    rw [Int.mul_assoc] at large
    rw [Int.mul_assoc]
    omega

example (valid : GrekosVerify.Valid V h b) (empty : f ∅ = k) :
    ¬ Candidate V h f ↔ Refuted V h f b :=
  absent_iff valid empty

-- Expand both sides and give only the three semantic hypotheses on tests.
example (empty : f ∅ = k)
    (bounded : ∀ j q, (V.need j q).card ≤ b)
    (stable : ∀ (j : V.Index) (x : Fin k → ι → Bool), bits H ∘ x = h →
      (∀ i, V.rank i < V.rank j → V.require i x) →
      ∀ σ : Equiv.Perm (Fin k), h ∘ σ = h → (V.require j (x ∘ σ) ↔ V.require j x))
    (test : ∀ (j : V.Index) (x : Fin k → ι → Bool), bits H ∘ x = h →
      (∀ i, V.rank i < V.rank j → V.require i x) →
      (V.require j x ↔ ∀ q, V.pass j q (bits (V.need j q) ∘ x))) :
    (¬ ∃ x : Fin k → ι → Bool, bits H ∘ x = h ∧
      (∀ T : Finset ι, T.card ≤ k → reading (bag x) T = f T) ∧
      ∀ j, V.require j x) ↔
    (∃ S : Finset ι, S.card ≤ 2*k-1 ∧ ¬ ∃ U, Measured f k S U) ∨
    ¬ Measured f k H (bag h) ∨
    ∃ (j : V.Index) (q : Equiv.Perm (Fin k) → V.Probe j)
      (S : Finset ι) (inside : H ⊆ S),
      S.card ≤ H.card + k.factorial * b ∧
      ∃ useBits : ∀ σ, V.need j (q σ) ⊆ S,
        ∀ y : Fin k → S → Bool, Measured f k S (bag y) → narrow inside ∘ y = h →
          ∃ σ, ¬ V.pass j (q σ) (narrow (useBits σ) ∘ y) :=
  absent_iff (V := V) (h := h) (b := b) ⟨bounded, stable, test⟩ empty

end VerifyChecks

section ComposeChecks
open GrekosCompose GrekosVerify GrekosBinary Finset

variable {ι : Type*} {k n a b : ℕ} {D : Model ι k n}
  {x : Fin k → ι → Bool} {place f : Finset ι → ℕ}

-- Expand the solution predicate all the way down to the legal digits.
example : Solution D ↔ ∃ y : Fin k → ι → Bool,
    (∀ r, bits D.H (y r) = D.header r ∧
      ∀ t, D.accept t (D.header r) (bits (D.inspect t) (y r))) ∧
    ∃ z : ℕ → Fin (k+n) → ℤ,
      (∀ j < D.L, ∀ r, z j r ∈ Set.Icc (row D y j r).1 (row D y j r).2) ∧
      (∑ j ∈ range D.L, ((∑ r, z j r) - D.e j) * D.Q^j) ≡
        D.a * D.Q^D.L [ZMOD D.T * D.Q^D.L] :=
  Iff.rfl

example (bd : Bounds D) (ok : ∀ r, Good D r (x r)) :
    Equation D x ↔ ∀ s, feasible D s (row D x) :=
  equation_iff bd ok

example (σ : Equiv.Perm (Fin k)) (hdr : D.header ∘ σ = D.header) :
    aggregate (row D (x ∘ σ)) = aggregate (row D x) :=
  aggregate_perm D x σ hdr

variable [DecidableEq ι]

example (s : Span D.L D.width) (laws : Probes D a b) (q : Probe D s) :
    (need D s q).card ≤ max a ((D.width+1)*k*b) :=
  need_bound s laws q

example (s : Span D.L D.width) (laws : Probes D a b) (ok : ∀ r, Good D r (x r)) :
    feasible D s (row D x) ↔
      ∀ q, feasible D s (opened D s q (bits (need D s q) ∘ x)) :=
  probe_iff s laws ok

example (laws : Probes D a b) : Valid (tests D) D.header (budget D a b) :=
  GrekosCompose.valid laws

example (bd : Bounds D) :
    Candidate (tests D) D.header f ↔ ∃ y : Fin k → ι → Bool, (∀ r, Good D r (y r)) ∧
      (∀ U : Finset ι, U.card ≤ k → reading (bag y) U = f U) ∧ Equation D y :=
  decoded_iff bd

example (bd : Bounds D) (laws : Probes D a b) (empty : f ∅ = k) :
    (¬ ∃ y : Fin k → ι → Bool, (∀ r, Good D r (y r)) ∧
      (∀ U : Finset ι, U.card ≤ k → reading (bag y) U = f U) ∧ Equation D y) ↔
    Refuted (tests D) D.header f (budget D a b) :=
  decoded_absent_iff bd laws empty

example (bd : Bounds D) (d : Displays D place) (ok : ∀ r, Good D r (x r))
    (eq : Equation D x) (U : Finset ι) (ne : U.Nonempty) (size : U.card ≤ k) :
    counts D (place U) = {reading (bag x) U} :=
  forced_count bd d ok eq U ne size

example (bd : Bounds D) (d : Displays D place) (ok : ∀ r, Good D r (x r))
    (eq : Equation D x) :
    ∀ U : Finset ι, U.card ≤ k → reading (bag x) U = table D place U :=
  forced_table bd d ok eq

example (bd : Bounds D) (d : Displays D place) :
    Solution D ↔ Candidate (tests D) D.header (table D place) :=
  solution_iff bd d

example (bd : Bounds D) (d : Displays D place) (laws : Probes D a b) :
    ¬ Solution D ↔ Refuted (tests D) D.header (table D place) (budget D a b) :=
  GrekosCompose.absent_iff bd d laws

-- A zero terminal modulus gives exact signed equality.
example (bd : Bounds D) (d : Displays D place) (laws : Probes D a b) (zero : D.T = 0) :
    (¬ ∃ y : Fin k → ι → Bool, (∀ r, Good D r (y r)) ∧
      ∃ z : ℕ → Fin (k+n) → ℤ,
        (∀ j < D.L, ∀ r, z j r ∈ Set.Icc (row D y j r).1 (row D y j r).2) ∧
        (∑ j ∈ range D.L, ((∑ r, z j r) - D.e j) * D.Q^j) = D.a * D.Q^D.L) ↔
      Refuted (tests D) D.header (table D place) (budget D a b) := by
  simpa only [Solution, Equation, zero, zero_mul, Int.ModEq, Int.emod_zero] using
    GrekosCompose.absent_iff bd d laws

example (bd : Bounds D) (d : Displays D place) (laws : Probes D a b) (no : ¬ Solution D) :
    ∃ P ⊆ range D.L, P.card ≤
      (∑ t ∈ range (k+1), (max (2*k-1)
        (D.H.card + k.factorial * max a ((D.width+1)*k*b))).choose t) + (D.width+1) ∧
      ∀ v : ℕ → ℤ, (∀ j < D.L, |v j| ≤ 2*D.Q) →
        (∀ j ∈ P, v j = D.e j) → ¬ Solution {D with e := v} :=
  pinning bd d laws no

end ComposeChecks

section HeightChecks
open GrekosHeight Finset

section
variable {p m C L : ℕ}
variable {x y : Tuple p} {a b : ℕ}

example (rows : Forced m x y) (arity : p + 1 = m) :
    2 ≤ x.full.card ∧ 2 ≤ y.full.card ∧ x.fullᶜ.card + y.fullᶜ.card ≤ m-3 :=
  Forced.counts rows arity

example (rows : Forced m x y) (arity : p + 1 = m)
    (cx : x.Bounded C) (cy : y.Bounded C) (left : x.Inherits a) (right : y.Inherits b) :
    a + b ≤ (m-3) * C :=
  joint_bound rows arity cx cy left right

example (rows : Forced m x y) (arity : p + 1 = m)
    (cx : x.Bounded C) (cy : y.Bounded C) (left : x.Inherits a) :
    a + ∑ i, y.lower i ≤ (m-3) * C ∧ a + ∑ i, y.upper i ≤ (m-3) * C :=
  complementary_bounds rows arity cx cy left

example {x y : Tuple 2} (rows : Forced 3 x y)
    (cx : x.Bounded C) (cy : y.Bounded C) (left : x.Inherits a) (right : y.Inherits b)
    {α : Type*} {c mark : α} (retained : c ≠ mark → ∃ i, i ∉ x.full) :
    x.full = univ ∧ y.full = univ ∧ a = 0 ∧ b = 0 ∧ c = mark :=
  order_four rows cx cy left right retained

example (rows : Forced m x y) (arity : p + 1 = m)
    {S : Fin p → Set ℕ} {lo hi : Fin p → ℕ}
    (bounds : ∀ i, S i ⊆ Set.Icc (lo i) (hi i))
    (ends : ∀ i, lo i ∈ S i ∧ hi i ∈ S i)
    (cap : ∀ i, hi i ≤ L) (full : ∀ i ∈ y.full, S i = Set.Icc 0 L) :
    (∑ i, lo i) + 2 * L ≤ ∑ i, hi i ∧
    ∀ n ∈ Set.Icc (∑ i, lo i) (∑ i, hi i),
      ∃ f : Fin p → ℕ, (∀ i, f i ∈ S i) ∧ ∑ i, f i = n :=
  complementary_heights rows arity bounds ends cap full

end

section
variable {m C p : ℕ} (s : Scale m C)

example (n e : Endpoint) (hn : n.Small m) (he : e.Small m)
    (bound : n.weight + e.weight ≤ (m-3)*C) :
    (n.lead < m*(C : ℤ)-e.lead ∧ n.val s + (s.G+1)/2 ≤ s.K - e.val s) ∨
    (m*(C : ℤ)-e.lead ≤ n.lead ∧ s.K - e.val s + (3*C*s.Δ-2*m) ≤ n.val s ∧
      (m*(C : ℤ)-e.lead < n.lead → s.K - e.val s + (s.G+1)/2 ≤ n.val s)) :=
  crossed s n e hn he bound

example (A Z e : Endpoint) (ha : A.Small m) (hz : Z.Small m) (he : e.Small m)
    (bound : A.weight + Z.weight + e.weight ≤ (m-3)*C)
    (inside : s.K - e.val s ∈ Set.Icc (A.val s) (Z.val s)) :
    A.lead < m*(C : ℤ)-e.lead ∧ m*(C : ℤ)-e.lead ≤ Z.lead :=
  displaced s A Z e ha hz he bound inside

example {x y : Tuple p} (rows : Forced m x y) (arity : p + 1 = m)
    (cx : x.Bounded C) (cy : y.Bounded C) (A Z a b : Endpoint)
    (row : x.Inherits (A.weight + Z.weight))
    (lo : y.Inherits a.weight) (hi : y.Inherits b.weight)
    (hA : A.Small m) (hZ : Z.Small m) (ha : a.Small m) (hb : b.Small m)
    (nominal : A.val s + 10*m*s.G ≤ Z.val s)
    (actual : a.val s + 2*s.L ≤ b.val s)
    (meets : max (A.val s) (s.K - b.val s) ≤ min (Z.val s) (s.K - a.val s)) :
    4*m*s.H ≤ s.margin ∧
    max (A.val s) (s.K - b.val s) + s.margin ≤ min (Z.val s) (s.K - a.val s) :=
  clipped_width s rows arity cx cy A Z a b row lo hi hA hZ ha hb nominal actual meets

end

section
variable {m n B d : ℕ}

example (cap : Fin m → ℕ) (fits : n ≤ ∑ i, cap i) :
    ∃ t : Fin m → ℕ, (∀ i, t i ≤ cap i) ∧ ∑ i, t i = n :=
  distribute cap fits

example {sel : ℕ → Fin m} {t : Fin m → ℕ} {i : Fin m}
    (mem : n ∈ slot B d sel t i) : n ≤ t i * B^d + (B^d-1) :=
  slot_bound mem

example (pos : 0 < B) (d : ℕ) (sel : ℕ → Fin m) (t : Fin m → ℕ) :
    (∑ i, slot B d sel t i) = Set.Icc 0 (((∑ i, t i) + 1) * B^d - 1) :=
  displacement_range pos d sel t

end

section
variable {m H w B d : ℕ}

example (pos : 0 < H) (wide : 4*m*H ≤ w) (room : Fin m → ℕ)
    (reserve : ∀ i, H-1 ≤ room i) (total : w ≤ ∑ i, room i) :
    ∃ t : Fin m → ℕ, (∑ i, t i) = w/(2*H) ∧ ∀ i, t i * H + (H-1) ≤ room i :=
  capacities pos wide room reserve total

example (order : 3 ≤ m) (pos : 0 < B) (d : ℕ)
    (l u z v : Fin m → ℕ) (a b : ℕ)
    (low : ∑ i, z i = a) (high : ∑ i, v i = b)
    (left : ∀ i, l i ≤ z i ∧ z i + (B^d-1) ≤ u i)
    (right : ∀ i, l i + (B^d-1) ≤ v i ∧ v i ≤ u i)
    (wide : a + 4*m*B^d ≤ b) :
    ∃ t r : Fin m → ℕ,
      (∑ i, t i) = (b-a)/(2*B^d) ∧ (∑ i, r i) = (b-a)/(2*B^d) ∧
      ∀ sel sel' : ℕ → Fin m,
        (∀ i, lowerRow B d z t sel i ⊆ Set.Icc (l i) (u i) ∧
          upperRow B d v r sel' i ⊆ Set.Icc (l i) (u i)) ∧
        (∑ i, lowerRow B d z t sel i) ∪ (∑ i, upperRow B d v r sel' i) = Set.Icc a b :=
  guarded_rows order pos d l u z v a b low high left right wide

end

section
variable {m C : ℕ} {s : Scale m C}

example (s : Scale m C) (f : Fin m → Endpoint) :
    (aggregate f).val s = ∑ i, (f i).val s :=
  aggregate_val s f

example (f : Fin m → Endpoint) (hf : ∀ i, (f i).Small 1) :
    (aggregate f).Small m :=
  aggregate_small f hf

example (r : Resolution s) (l u : Fin m → Endpoint) (h : Profile s l u)
    (e : Endpoint) (small : e.Small m)
    (joint : (aggregate l).weight + (aggregate u).weight + e.weight ≤ (m-3)*C)
    (inside : s.K - e.val s ∈ Set.Icc ((aggregate l).val s) ((aggregate u).val s))
    (R : Fin m → ℤ) (tiny : ∀ i, |R i| ≤ r.D) (zero : ∑ i, R i = 0) :
    ∃ z : Fin m → Anchor, Split r l u e R z :=
  displaced_anchors r l u h e small joint inside R tiny zero

end

section
variable {m C p B d L : ℕ} {s : Scale m C}

example (r : Resolution s) (pos : 0 < B) (height : s.H = (↑(B^d) : ℤ))
    (limit : s.L = L) {x y : Tuple p} (rows : Forced m x y) (arity : p+1 = m)
    (cx : x.Bounded C) (cy : y.Bounded C) (l u : Fin m → Endpoint) (profile : Profile s l u)
    (legal : ∀ i, 0 ≤ (l i).val s ∧ (l i).val s + 10*s.G ≤ (u i).val s)
    (row : x.Inherits ((aggregate l).weight + (aggregate u).weight))
    (a b : Endpoint) (lo : y.Inherits a.weight) (hi : y.Inherits b.weight)
    (ha : a.Small m) (hb : b.Small m) (S : Fin p → Set ℕ) (f g : Fin p → ℕ)
    (bounds : ∀ i, S i ⊆ Set.Icc (f i) (g i)) (ends : ∀ i, f i ∈ S i ∧ g i ∈ S i)
    (cap : ∀ i, g i ≤ L) (full : ∀ i ∈ y.full, S i = Set.Icc 0 L)
    (first : a.val s = ↑(∑ i, f i)) (last : b.val s = ↑(∑ i, g i))
    (R₁ R₂ : Fin m → ℤ) (tiny₁ : ∀ i, |R₁ i| ≤ r.D) (zero₁ : ∑ i, R₁ i = 0)
    (tiny₂ : ∀ i, |R₂ i| ≤ r.D) (zero₂ : ∑ i, R₂ i = 0)
    (meets : max ((aggregate l).val s) (s.K - b.val s) ≤
      min ((aggregate u).val s) (s.K - a.val s)) :
    let e₁ := max ((aggregate l).val s) (s.K - b.val s)
    let e₂ := min ((aggregate u).val s) (s.K - a.val s)
    4*m*s.H ≤ s.margin ∧ e₁ + s.margin ≤ e₂ ∧
    ∃ z v t q : Fin m → ℕ, ↑(∑ i, z i) = e₁ ∧ ↑(∑ i, v i) = e₂ ∧
      Placed r l u l b R₁ z ∧ Placed r l u u a R₂ v ∧
      (∑ i, t i) = (e₂.toNat-e₁.toNat)/(2*B^d) ∧
      (∑ i, q i) = (e₂.toNat-e₁.toNat)/(2*B^d) ∧
      ∀ sel sel' : ℕ → Fin m,
        (∀ i, lowerRow B d z t sel i ⊆ Set.Icc ((l i).val s).toNat ((u i).val s).toNat ∧
          upperRow B d v q sel' i ⊆ Set.Icc ((l i).val s).toNat ((u i).val s).toNat) ∧
        let completed := (∑ i, lowerRow B d z t sel i) ∪ (∑ i, upperRow B d v q sel' i)
        completed = Set.Icc e₁.toNat e₂.toNat ∧
        ∀ n ∈ completed, ∃ w : Fin p → ℕ, (∀ i, w i ∈ S i) ∧ (n : ℤ) + ↑(∑ i, w i) = s.K :=
  guarded_cover r pos height limit rows arity cx cy l u profile legal row a b lo hi ha hb
    S f g bounds ends cap full first last R₁ R₂ tiny₁ zero₁ tiny₂ zero₂ meets

end

section

example {m C : ℕ} {s : Scale m C} (r : Resolution s)
    (B : ℤ) (d : ℕ) (leading : r.W = B*B^(d+1)) (weight : r.Y = powers B (d+1))
    (z : Anchor) (t : ℤ) (v : ℕ → ℤ) :
    z.val r + t*B^(d+1) + ∑ j ∈ range (d+1), v j * B^j =
      (B*z.J - z.α + t)*B^(d+1) +
        ∑ j ∈ range (d+1), ((if j = 0 then z.ε else -z.α) + v j) * B^j :=
  anchor_expansion r B d leading weight z t v

example {ι : Type*} [Fintype ι] (B : ℤ) (a c e : ι → ℤ) (large : 2 ≤ B)
    (small : ∀ i, 10*|c i| < B) :
    ∃ N : ℕ, ∀ d ≥ N, ∀ i,
      0 < a i * B^(d+1) - c i * powers B d + e i ↔
        0 < a i ∨ (a i = 0 ∧ (c i < 0 ∨ (c i = 0 ∧ 0 < e i))) :=
  stable_tests B a c e large small

end

section
variable {ρ : Type*} {p : ℕ}

example (E : ρ × Fin p → ℕ) (r : ρ) (R : ℤ) :
    ∑ i, R * perturb E r i = 0 :=
  perturb_sum E r R

variable [Fintype ρ]

example (E : ρ × Fin p → ℕ) (inj : Function.Injective E)
    (f : ρ → Fin (p+1) → ℕ) (size : ∑ r, ∑ i, f r i ≤ 2*(p+1))
    (cancel : ∑ r, ∑ i, (f r i : ℤ) * perturb E r i = 0) :
    ∀ r i, f r i = f r (Fin.last p) :=
  perturb_rigid E inj f size cancel

end

section
variable {ρ : Type*} [Fintype ρ] {m p C : ℕ} {s : Scale m C}

example (f : ρ → Fin m → ℕ) (size : ∑ r, ∑ i, f r i ≤ 2*m)
    (a : ρ → Fin m → ℤ) {A R D : ℤ} (cap : 0 ≤ A) (bound : ∀ r i, |a r i| ≤ A)
    (pos : 0 < R) (large : 100*(m : ℤ)^2*R*(1+A) < D) :
    2*m*|R * weighted f a| < D :=
  perturb_small f size a cap bound pos large

example {s : Scale (p+1) C} (res : Resolution s)
    (E : ρ × Fin p → ℕ) (inj : Function.Injective E)
    (f : ρ → Fin (p+1) → ℕ) (size : ∑ r, ∑ i, f r i ≤ 2*(p+1))
    (used : ∃ r i, 0 < f r i) (missing : ∀ r, ∃ i, f r i = 0)
    {A R : ℤ} (cap : 0 ≤ A) (bound : ∀ r i, |perturb E r i| ≤ A)
    (rp : 0 < R)
    (step : (↑(p+1 : ℕ) : ℤ)*R ∣ res.D)
    (large : 100*(↑(p+1 : ℕ) : ℤ)^2*R*(1+A) < res.D)
    (z : ρ → Fin (p+1) → Anchor)
    (split : ∀ r, ∃ l u e, Split res l u e (fun i => R*perturb E r i) (z r))
    (N : ℤ) :
    R ≤ |res.D*N - weighted f (fun r i => (z r i).α)| :=
  displaced_discrepancy res E inj f size used missing cap bound rp step large z split N

example (r : Resolution s) {x y : Tuple p} (rows : Forced m x y)
    (arity : p+1 = m) (cx : x.Bounded C) (cy : y.Bounded C)
    (l u l' u' : Fin m → Endpoint)
    (left : x.Inherits ((aggregate l).weight + (aggregate u).weight))
    (right : y.Inherits ((aggregate l').weight + (aggregate u').weight))
    (a b : Fin m → ℕ)
    (first : ∀ i, a i = (l i).weight ∨ a i = (u i).weight)
    (second : ∀ i, b i = (l' i).weight ∨ b i = (u' i).weight) :
    100*((m : ℤ)+1) < 3*C*r.D ∧
    3*C*r.D ≤ r.D*(m*(C : ℤ) - ↑(∑ i, a i) - ↑(∑ i, b i)) :=
  nominal_discrepancy r rows arity cx cy l u l' u' left right a b first second

example (r : Resolution s) (B c : ℤ) (a : Fin (2*m) → ℤ)
    (cap : ∀ i, |a i| ≤ ((C : ℤ)+2)*r.D)
    (radix : 2*(r.D*(2*m*((C : ℤ)+2)+m*C)) < B)
    (carry : |c| ≤ 100*((m : ℤ)+1))
    (lower : 100*((m : ℤ)+1) < |r.D*(m*(C : ℤ)) - ∑ i, a i|) :
    |r.D*(m*(C : ℤ)) - ∑ i, a i| ≤ r.D*(2*m*((C : ℤ)+2)+m*C) ∧
    ¬ B ∣ r.D*(m*(C : ℤ)) - ∑ i, a i + c :=
  guard_digit r B c a cap radix carry lower

end

end HeightChecks
LEAN

for name in "${modules[@]}"; do
    ns=GrekosFour
    if [[ "$name" == GrekosExact* || "$name" == GrekosSixLift ]]; then ns=GrekosExact; fi
    if [[ "$name" == GrekosFourMoments ]]; then ns=GrekosFour.Moments; fi
    if [[ "$name" == GrekosSixSample ]]; then ns=GrekosSix; fi
    if [[ "$name" == GrekosSixGuard ]]; then ns=GrekosSix.Guard; fi
    if [[ "$name" == GrekosBinary ]]; then ns=GrekosBinary; fi
    if [[ "$name" == GrekosSchedule* ]]; then ns=GrekosSchedule; fi
    if [[ "$name" == GrekosGuard* ]]; then ns=GrekosGuard; fi
    if [[ "$name" == GrekosVerify* ]]; then ns=GrekosVerify; fi
    if [[ "$name" == GrekosCompose* ]]; then ns=GrekosCompose; fi
    if [[ "$name" == GrekosHeight* ]]; then ns=GrekosHeight; fi
    awk -v ns="$ns" '/^theorem / { print "#print axioms " ns "." $2 }' "$name.lean" >>Audit.lean
done
test "$(grep -c '^example ' Audit.lean)" -eq 190
test "$(grep -c '^#print axioms ' Audit.lean)" -eq 158
"${check[@]}" Audit.lean | tee audit.txt
allowed='does not depend on any axioms$|depends on axioms: \[(Quot\.sound|propext(, (Classical\.choice, )?Quot\.sound)?)\]$'
test "$(grep -Ec "$allowed" audit.txt)" -eq 158
echo 'Checked 42 local modules, 158 theorem signatures, 32 additional statements and 158 axiom reports.'
leanchecker -v "${prior[@]/#/Conjectures.}" "${modules[@]}"
