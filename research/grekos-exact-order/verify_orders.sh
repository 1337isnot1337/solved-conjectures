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
         GrekosExactMark GrekosExactLimit GrekosExactOrder
         GrekosFourMoments GrekosFourCarries GrekosFourResets)
for name in "${modules[@]}"; do
    echo "Checking $name"
    cp "$here/$name.lean" .
    "${check[@]}" -o "$name.olean" "$name.lean"
done

cat >Audit.lean <<'LEAN'
import GrekosExactOrder
import GrekosFourMoments
import GrekosFourResets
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

-- Check the two explicit orders, including the number of summands after deletion.
example (gap : ∀ s : Stage 4, ∀ b ∈ s.C, ∃ t : Stage 4,
    (∀ x ≤ s.R, x ∈ s.A ↔ x ∈ t.A) ∧ t.C = s.C ∧
    ∃ N > s.R, N ≤ t.R ∧ N ∉ (6 : ℕ) • (t.A \ {b})) : S 4 = 7 :=
  order_of_gap_extension (h := 4) (by decide) gap

example (gap : ∀ s : Stage 5, ∀ b ∈ s.C, ∃ t : Stage 5,
    (∀ x ≤ s.R, x ∈ s.A ↔ x ∈ t.A) ∧ t.C = s.C ∧
    ∃ N > s.R, N ≤ t.R ∧ N ∉ (8 : ℕ) • (t.A \ {b})) : S 5 = 9 :=
  order_of_gap_extension (h := 5) (by decide) gap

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
LEAN

for name in "${modules[@]}"; do
    ns=GrekosFour
    if [[ "$name" == GrekosExact* ]]; then ns=GrekosExact; fi
    if [[ "$name" == GrekosFourMoments ]]; then ns=GrekosFour.Moments; fi
    awk -v ns="$ns" '/^theorem / { print "#print axioms " ns "." $2 }' "$name.lean" >>Audit.lean
done
test "$(grep -c '^example ' Audit.lean)" -eq 41
test "$(grep -c '^#print axioms ' Audit.lean)" -eq 31
"${check[@]}" Audit.lean | tee audit.txt
allowed='does not depend on any axioms$|depends on axioms: \[propext(, (Classical.choice, )?Quot.sound)?\]$'
test "$(grep -Ec "$allowed" audit.txt)" -eq 31
echo 'Checked 31 theorem signatures, ten additional statement checks and 31 axiom reports.'
leanchecker -v "${prior[@]/#/Conjectures.}" "${modules[@]}"
