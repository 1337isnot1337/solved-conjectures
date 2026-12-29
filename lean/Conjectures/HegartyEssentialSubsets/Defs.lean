import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hegarty's essential subsets: definitions and the Erdős–Graham criterion

Definitions of sums of exactly `d` terms, integer bases, essential subsets and the
minimum directed diameter `D_k(N)` of the cyclic group `ZMod N`, together with the
criterion of `proof.md` ("A prime for each essential set"): for a set `A ⊆ ℕ` with
`h A` cofinite and a finite `Y`, the set `A \ Y` is a basis of some order if and only if
no prime confines all of `A \ Y` to one residue class.
-/

namespace HegartyEssentialSubsets

open Multiset

/-- `n` is a sum of exactly `d` members of `A`, repetitions allowed. -/
def IsSumOf (A : Set ℕ) (d n : ℕ) : Prop :=
  ∃ s : Multiset ℕ, card s = d ∧ (∀ x ∈ s, x ∈ A) ∧ s.sum = n

/-- Every sufficiently large integer is a sum of exactly `h` members of `A`
(that is, `h A` is cofinite in `ℕ`). -/
def OrderAtMost (A : Set ℕ) (h : ℕ) : Prop :=
  ∃ N, ∀ n ≥ N, IsSumOf A h n

/-- `A` is a basis (of some order). -/
def IsBasis (A : Set ℕ) : Prop :=
  ∃ h, OrderAtMost A h

/-- `A` is a basis of order exactly `h`: `h A` is cofinite and `h` is least. -/
def HasExactOrder (A : Set ℕ) (h : ℕ) : Prop :=
  OrderAtMost A h ∧ ∀ h' < h, ¬ OrderAtMost A h'

/-- A finite set `Y ⊆ A` is essential for `A` if removing it destroys the basis property
at every order, and `Y` is minimal under inclusion with this property. -/
def IsEssential (A : Set ℕ) (Y : Finset ℕ) : Prop :=
  (↑Y : Set ℕ) ⊆ A ∧ ¬ IsBasis (A \ ↑Y) ∧ ∀ Z ⊂ Y, IsBasis (A \ ↑Z)

/-- Every residue modulo `N` is a sum of at most `t` members of `S`. -/
def CoversWithin {N : ℕ} (S : Finset (ZMod N)) (t : ℕ) : Prop :=
  ∀ x : ZMod N, ∃ s : Multiset (ZMod N), card s ≤ t ∧ (∀ a ∈ s, a ∈ S) ∧ s.sum = x

/-- `D_k(N)`: the least `t` such that some set of `k` nonzero residues modulo `N`
represents every residue as a sum of at most `t` of its members. -/
noncomputable def minDiam (k N : ℕ) : ℕ :=
  sInf {t | ∃ S : Finset (ZMod N), S.card = k ∧ (0 : ZMod N) ∉ S ∧ CoversWithin S t}

/-! ### Elementary facts about sums -/

theorem isSumOf_zero (A : Set ℕ) : IsSumOf A 0 0 := ⟨0, by simp⟩

theorem IsSumOf.add {A : Set ℕ} {d e n m : ℕ} (h₁ : IsSumOf A d n) (h₂ : IsSumOf A e m) :
    IsSumOf A (d + e) (n + m) := by
  obtain ⟨s, hs, hsA, rfl⟩ := h₁
  obtain ⟨t, ht, htA, rfl⟩ := h₂
  refine ⟨s + t, by simp [hs, ht], ?_, by simp⟩
  intro x hx
  rcases Multiset.mem_add.1 hx with hx | hx
  · exact hsA x hx
  · exact htA x hx

theorem isSumOf_single {A : Set ℕ} {a : ℕ} (ha : a ∈ A) : IsSumOf A 1 a :=
  ⟨{a}, by simp, by simpa using ha, by simp⟩

theorem IsSumOf.mono {A B : Set ℕ} {d n : ℕ} (h : IsSumOf A d n) (hAB : A ⊆ B) :
    IsSumOf B d n := by
  obtain ⟨s, hs, hsA, hsum⟩ := h
  exact ⟨s, hs, fun x hx => hAB (hsA x hx), hsum⟩

/-- Sums of a multiset of `A`-terms, each replaced by a sum of `m` terms of `B`
equal to it plus `S`. -/
theorem isSumOf_shift {A B : Set ℕ} {m S : ℕ} (hAB : ∀ a ∈ A, IsSumOf B m (a + S)) :
    ∀ s : Multiset ℕ, (∀ x ∈ s, x ∈ A) → IsSumOf B (card s * m) (s.sum + card s * S) := by
  intro s
  induction s using Multiset.induction_on with
  | empty => intro _; simpa using isSumOf_zero B
  | cons a s ih =>
    intro hs
    have h1 := hAB a (hs a (Multiset.mem_cons_self a s))
    have h2 := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    have := h1.add h2
    convert this using 1 <;> simp [Multiset.card_cons, Multiset.sum_cons] <;> ring

theorem orderAtMost_of_shift {A B : Set ℕ} {h m S : ℕ} (hA : OrderAtMost A h)
    (hAB : ∀ a ∈ A, IsSumOf B m (a + S)) : OrderAtMost B (h * m) := by
  obtain ⟨N, hN⟩ := hA
  refine ⟨N + h * S, fun n hn => ?_⟩
  obtain ⟨s, hs, hsA, hsum⟩ := hN (n - h * S) (by omega)
  have := isSumOf_shift hAB s hsA
  rw [hs, hsum, Nat.sub_add_cancel (by omega)] at this
  exact this

/-! ### Residue obstructions -/

theorem IsSumOf.modEq {B : Set ℕ} {p r d n : ℕ} (hB : ∀ b ∈ B, b ≡ r [MOD p])
    (h : IsSumOf B d n) : n ≡ d * r [MOD p] := by
  obtain ⟨s, rfl, hsB, rfl⟩ := h
  induction s using Multiset.induction_on with
  | empty => simp; rfl
  | cons a s ih =>
    have h1 := hB a (hsB a (Multiset.mem_cons_self a s))
    have h2 := ih (fun x hx => hsB x (Multiset.mem_cons_of_mem hx))
    have := Nat.ModEq.add h1 h2
    simpa [Multiset.sum_cons, Multiset.card_cons, add_mul, add_comm] using this

theorem not_isBasis_of_modEq {B : Set ℕ} {p r : ℕ} (hp : 2 ≤ p)
    (hB : ∀ b ∈ B, b ≡ r [MOD p]) : ¬ IsBasis B := by
  rintro ⟨h, N, hN⟩
  have h1 := (hN N le_rfl).modEq hB
  have h2 := (hN (N + 1) (by omega)).modEq hB
  have h3 : N + 1 ≡ N + 0 [MOD p] := by simpa using h2.trans h1.symm
  have h4 := Nat.ModEq.add_left_cancel' N h3
  have : p ∣ 1 := (Nat.modEq_zero_iff_dvd).1 h4
  have := Nat.le_of_dvd one_pos this
  omega

/-! ### The Erdős–Graham criterion -/

section Criterion

variable (B : Set ℕ) (b₀ : ℕ)

/-- Integers that are a difference of two equally long sums of members of `B`. -/
def Good (z : ℤ) : Prop :=
  ∃ P Q : Multiset ℕ, (∀ x ∈ P, x ∈ B) ∧ (∀ x ∈ Q, x ∈ B) ∧ card P = card Q ∧
    ((P.sum : ℕ) : ℤ) - (Q.sum : ℕ) = z

variable {B}

theorem good_zero : Good B 0 := ⟨0, 0, by simp⟩

theorem Good.add {z w : ℤ} (hz : Good B z) (hw : Good B w) : Good B (z + w) := by
  obtain ⟨P, Q, hP, hQ, hc, rfl⟩ := hz
  obtain ⟨P', Q', hP', hQ', hc', rfl⟩ := hw
  refine ⟨P + P', Q + Q', ?_, ?_, by simp [hc, hc'], by push_cast [Multiset.sum_add]; ring⟩
  · intro x hx; rcases Multiset.mem_add.1 hx with hx | hx
    · exact hP x hx
    · exact hP' x hx
  · intro x hx; rcases Multiset.mem_add.1 hx with hx | hx
    · exact hQ x hx
    · exact hQ' x hx

theorem Good.neg {z : ℤ} (hz : Good B z) : Good B (-z) := by
  obtain ⟨P, Q, hP, hQ, hc, rfl⟩ := hz
  exact ⟨Q, P, hQ, hP, hc.symm, by ring⟩

theorem Good.sub {z w : ℤ} (hz : Good B z) (hw : Good B w) : Good B (z - w) := by
  simpa [sub_eq_add_neg] using hz.add hw.neg

theorem Good.natMul {z : ℤ} (hz : Good B z) (c : ℕ) : Good B (c * z) := by
  induction c with
  | zero => simpa using good_zero
  | succ c ih => simpa [add_mul] using ih.add hz

theorem Good.intMul {z : ℤ} (hz : Good B z) (c : ℤ) : Good B (c * z) := by
  rcases Int.eq_nat_or_neg c with ⟨n, rfl | rfl⟩
  · exact hz.natMul n
  · simpa [neg_mul] using (hz.natMul n).neg

theorem good_diff {b b' : ℕ} (hb : b ∈ B) (hb' : b' ∈ B) : Good B ((b : ℤ) - b') :=
  ⟨{b}, {b'}, by simpa using hb, by simpa using hb', by simp, by simp⟩

/-- If no prime confines `B` to a single residue class, every integer is `Good`. -/
theorem good_all (hB : ∀ p, p.Prime → ∀ r, ∃ b ∈ B, ¬ b ≡ r [MOD p]) (z : ℤ) :
    Good B z := by
  obtain ⟨b₀, hb₀, -⟩ := hB 2 Nat.prime_two 0
  obtain ⟨b₁, hb₁, hne⟩ := hB 2 Nat.prime_two b₀
  have hne' : b₁ ≠ b₀ := by rintro rfl; exact hne rfl
  have hex : ∃ n : ℕ, 0 < n ∧ Good B n := by
    rcases lt_or_gt_of_ne hne' with h | h
    · refine ⟨b₀ - b₁, by omega, ?_⟩
      have := good_diff hb₀ hb₁
      rwa [show ((b₀ - b₁ : ℕ) : ℤ) = (b₀ : ℤ) - b₁ by omega]
    · refine ⟨b₁ - b₀, by omega, ?_⟩
      have := good_diff hb₁ hb₀
      rwa [show ((b₁ - b₀ : ℕ) : ℤ) = (b₁ : ℤ) - b₀ by omega]
  classical
  set g := Nat.find hex with hg
  have hgpos : 0 < g := (Nat.find_spec hex).1
  have hgood : Good B g := (Nat.find_spec hex).2
  have hdvd : ∀ w, Good B w → (g : ℤ) ∣ w := by
    intro w hw
    have hr : Good B (w % g) := by
      have := hw.sub (hgood.intMul (w / g))
      rwa [show w - w / g * g = w % g by rw [Int.emod_def]; ring] at this
    have h0 : 0 ≤ w % g := Int.emod_nonneg _ (by omega)
    have h1 : w % g < g := Int.emod_lt_of_pos _ (by omega)
    by_contra hnd
    have hpos : 0 < w % g := by
      rcases h0.lt_or_eq with h | h
      · exact h
      · exact absurd (Int.dvd_of_emod_eq_zero h.symm) hnd
    have := Nat.find_min hex (m := (w % g).toNat) (by omega)
    apply this
    refine ⟨by omega, ?_⟩
    rwa [Int.toNat_of_nonneg h0]
  have hg1 : g = 1 := by
    by_contra hg1
    have hp := Nat.minFac_prime hg1
    obtain ⟨b, hb, hnb⟩ := hB _ hp b₀
    apply hnb
    rw [Nat.modEq_iff_dvd]
    have h1 := hdvd _ (good_diff hb₀ hb)
    exact (Int.natCast_dvd_natCast.2 (Nat.minFac_dvd g)).trans h1
  simpa [hg1] using hgood.intMul z

end Criterion

/-- Erdős–Graham direction: if no prime confines `A \ Y` to one residue class then
`A \ Y` is a basis. -/
theorem isBasis_diff_of_forall {A : Set ℕ} {h : ℕ} (hA : OrderAtMost A h) (Y : Finset ℕ)
    (hB : ∀ p, p.Prime → ∀ r, ∃ b ∈ A \ ↑Y, ¬ b ≡ r [MOD p]) : IsBasis (A \ ↑Y) := by
  classical
  set B := A \ (↑Y : Set ℕ)
  obtain ⟨b₀, hb₀, -⟩ := hB 2 Nat.prime_two 0
  have hrep : ∀ y : ℕ, ∃ P Q : Multiset ℕ, (∀ x ∈ P, x ∈ B) ∧ (∀ x ∈ Q, x ∈ B) ∧
      card P = card Q ∧ y + Q.sum = b₀ + P.sum := by
    intro y
    obtain ⟨P, Q, hP, hQ, hc, he⟩ := good_all hB ((y : ℤ) - b₀)
    exact ⟨P, Q, hP, hQ, hc, by omega⟩
  have key : ∀ Y' : Finset ℕ, ∃ m S : ℕ, (∀ b ∈ B, IsSumOf B m (b + S)) ∧
      ∀ y ∈ Y', IsSumOf B m (y + S) := by
    intro Y'
    induction Y' using Finset.induction_on with
    | empty => exact ⟨1, 0, fun b hb => by simpa using isSumOf_single hb, by simp⟩
    | insert y Y' _ ih =>
      obtain ⟨m, S, hBm, hYm⟩ := ih
      obtain ⟨P, Q, hP, hQ, hc, he⟩ := hrep y
      have hQs : IsSumOf B (card Q) Q.sum := ⟨Q, rfl, hQ, rfl⟩
      have hPs : IsSumOf B (card P) P.sum := ⟨P, rfl, hP, rfl⟩
      refine ⟨m + card Q, S + Q.sum, fun b hb => ?_, fun z hz => ?_⟩
      · have := (hBm b hb).add hQs
        rwa [add_assoc] at this
      · rcases Finset.mem_insert.1 hz with rfl | hz
        · have := (hBm b₀ hb₀).add hPs
          rw [← hc] at *
          convert this using 1
          omega
        · have := (hYm z hz).add hQs
          rwa [add_assoc] at this
  obtain ⟨m, S, hBm, hYm⟩ := key Y
  refine ⟨h * m, orderAtMost_of_shift (S := S) hA (fun a ha => ?_)⟩
  by_cases hy : a ∈ Y
  · exact hYm a hy
  · exact hBm a ⟨ha, hy⟩

/-- The Erdős–Graham criterion for finite deletions from a set with `h A` cofinite. -/
theorem isBasis_diff_iff {A : Set ℕ} {h : ℕ} (hA : OrderAtMost A h) (Y : Finset ℕ) :
    IsBasis (A \ ↑Y) ↔ ∀ p, p.Prime → ∀ r, ∃ b ∈ A \ ↑Y, ¬ b ≡ r [MOD p] := by
  refine ⟨fun hB p hp r => ?_, isBasis_diff_of_forall hA Y⟩
  by_contra hcon
  push Not at hcon
  exact not_isBasis_of_modEq hp.two_le hcon hB

end HegartyEssentialSubsets
