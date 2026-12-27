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
         GrekosSixLift GrekosSixSample GrekosSixGuard GrekosBinary)
test "${#modules[@]}" -eq 18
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
LEAN

for name in "${modules[@]}"; do
    ns=GrekosFour
    if [[ "$name" == GrekosExact* || "$name" == GrekosSixLift ]]; then ns=GrekosExact; fi
    if [[ "$name" == GrekosFourMoments ]]; then ns=GrekosFour.Moments; fi
    if [[ "$name" == GrekosSixSample ]]; then ns=GrekosSix; fi
    if [[ "$name" == GrekosSixGuard ]]; then ns=GrekosSix.Guard; fi
    if [[ "$name" == GrekosBinary ]]; then ns=GrekosBinary; fi
    awk -v ns="$ns" '/^theorem / { print "#print axioms " ns "." $2 }' "$name.lean" >>Audit.lean
done
test "$(grep -c '^example ' Audit.lean)" -eq 103
test "$(grep -c '^#print axioms ' Audit.lean)" -eq 82
"${check[@]}" Audit.lean | tee audit.txt
allowed='does not depend on any axioms$|depends on axioms: \[propext(, (Classical.choice, )?Quot.sound)?\]$'
test "$(grep -Ec "$allowed" audit.txt)" -eq 82
echo 'Checked 18 local modules, 82 theorem signatures, 21 additional statements and 82 axiom reports.'
leanchecker -v "${prior[@]/#/Conjectures.}" "${modules[@]}"
