import Conjectures.HegartyEssentialSubsets.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Multiset.Filter
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A prime for each essential set, and the residue representation lemma

`proof.md`, section "A prime for each essential set": each essential set `Y` of a basis
`A` with `h A` cofinite has a prime `p` such that `A \ Y` lies in one residue class `r`
modulo `p` and every member of `Y` lies outside it; the prime determines `Y`.
For a finite family of essential sets with distinct witness primes, every residue vector
is represented, after the translation by a common member `a₀`, by at most `h - 1` terms
from the union of the family (`exists_rep_vector`).
-/

namespace HegartyEssentialSubsets

open Multiset

/-- The witness property: `A \ Y` lies in the class of `r` modulo the prime `p`,
and every member of `Y` lies outside it. -/
def PrimeWitness (A : Set ℕ) (Y : Finset ℕ) (p r : ℕ) : Prop :=
  p.Prime ∧ (∀ a ∈ A \ ↑Y, a ≡ r [MOD p]) ∧ ∀ y ∈ Y, ¬ y ≡ r [MOD p]

theorem exists_primeWitness {A : Set ℕ} {h : ℕ} (hA : OrderAtMost A h) {Y : Finset ℕ}
    (hY : IsEssential A Y) : ∃ p r, PrimeWitness A Y p r := by
  classical
  obtain ⟨hYA, hnot, hmin⟩ := hY
  have h1 := (not_congr (isBasis_diff_iff hA Y)).1 hnot
  push Not at h1
  obtain ⟨p, hp, r, hr⟩ := h1
  refine ⟨p, r, hp, hr, fun y hy hyr => ?_⟩
  have hsub : Y.erase y ⊂ Y := Finset.erase_ssubset hy
  apply not_isBasis_of_modEq hp.two_le (r := r) _ (hmin _ hsub)
  intro b ⟨hbA, hbZ⟩
  by_cases hby : b = y
  · subst hby; exact hyr
  · exact hr b ⟨hbA, fun hbY => hbZ (Finset.mem_erase.2 ⟨hby, hbY⟩)⟩

theorem nonempty_of_essential {A : Set ℕ} {h : ℕ} (hA : OrderAtMost A h) {Y : Finset ℕ}
    (hY : IsEssential A Y) : Y.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  exact hY.2.1 ⟨h, by simpa using hA⟩

/-- A set with `h A` cofinite is infinite. -/
theorem infinite_of_orderAtMost {A : Set ℕ} {h : ℕ} (hA : OrderAtMost A h) : A.Infinite := by
  intro hfin
  obtain ⟨M, hM⟩ := hfin.bddAbove
  obtain ⟨N, hN⟩ := hA
  obtain ⟨s, hs, hsA, hsum⟩ := hN (N + h * M + 1) (by omega)
  have : s.sum ≤ card s • M := Multiset.sum_le_card_nsmul s M (fun x hx => hM (hsA x hx))
  rw [hs, smul_eq_mul] at this
  omega

/-- The witness prime determines the essential set. -/
theorem eq_of_primeWitness {A : Set ℕ} (hA : A.Infinite) {Y Y' : Finset ℕ} {p r r' : ℕ}
    (hYA : (↑Y : Set ℕ) ⊆ A) (hYA' : (↑Y' : Set ℕ) ⊆ A)
    (hw : PrimeWitness A Y p r) (hw' : PrimeWitness A Y' p r') : Y = Y' := by
  classical
  obtain ⟨a, haA, haY⟩ := hA.exists_notMem_finset (Y ∪ Y')
  have h1 := hw.2.1 a ⟨haA, fun h => haY (Finset.mem_union_left _ h)⟩
  have h2 := hw'.2.1 a ⟨haA, fun h => haY (Finset.mem_union_right _ h)⟩
  have hrr : r ≡ r' [MOD p] := h1.symm.trans h2
  ext y
  constructor
  · intro hy
    by_contra hy'
    exact hw.2.2 y hy ((hw'.2.1 y ⟨hYA hy, hy'⟩).trans hrr.symm)
  · intro hy
    by_contra hy'
    exact hw'.2.2 y hy ((hw.2.1 y ⟨hYA' hy, hy'⟩).trans hrr)

/-! ### Representing residue vectors -/

section Rep

variable {ι : Type*}

theorem cast_eq_of_witness {A : Set ℕ} {Y : Finset ℕ} {p r a₀ a : ℕ}
    (hw : PrimeWitness A Y p r) (ha₀ : a₀ ∈ A \ ↑Y) (ha : a ∈ A \ ↑Y) :
    (a : ZMod p) = a₀ :=
  (ZMod.natCast_eq_natCast_iff _ _ _).2 ((hw.2.1 a ha).trans (hw.2.1 a₀ ha₀).symm)

/-- Representation lemma.  Let `Y i` (`i ∈ I`) be finite sets with witnesses at
pairwise distinct primes `p i`, and let `a₀ ∈ A` lie outside their union `U`.  Then every
residue vector `x` is represented as `∑_{y ∈ s} (y - a₀)` coordinatewise, with a multiset
`s` of at most `h - 1` members of `U`. -/
theorem exists_rep_vector {A : Set ℕ} {h : ℕ} (hA : OrderAtMost A h) (I : Finset ι)
    (Y : ι → Finset ℕ) (p r : ι → ℕ) (hw : ∀ i ∈ I, PrimeWitness A (Y i) (p i) (r i))
    (hinj : Set.InjOn p I) {a₀ : ℕ} (ha₀ : a₀ ∈ A)
    (ha₀U : ∀ i ∈ I, a₀ ∉ Y i) (x : ι → ℕ) :
    ∃ s : Multiset ℕ, card s ≤ h - 1 ∧ (∀ y ∈ s, y ∈ I.biUnion Y) ∧
      ∀ i ∈ I, (s.map (fun y : ℕ => (y : ZMod (p i)) - (a₀ : ZMod (p i)))).sum = (x i : ZMod (p i)) := by
  classical
  set U := I.biUnion Y
  obtain ⟨N, hN⟩ := hA
  have hp0 : ∀ i ∈ I, p i ≠ 0 := fun i hi => (hw i hi).1.ne_zero
  have hcop : Set.Pairwise (↑I : Set ι) (Function.onFun Nat.Coprime p) := by
    intro i hi j hj hij
    exact (Nat.coprime_primes (hw i hi).1 (hw j hj).1).2 (fun h => hij (hinj hi hj h))
  set c := Nat.chineseRemainderOfFinset (fun i => h * a₀ + x i) p I hp0 hcop
  set P := ∏ i ∈ I, p i
  have hP : 0 < P := Finset.prod_pos (fun i hi => Nat.pos_of_ne_zero (hp0 i hi))
  set M := U.sup id
  set n := (c : ℕ) + P * (N + h * M + 1)
  have hn : ∀ i ∈ I, n ≡ h * a₀ + x i [MOD p i] := by
    intro i hi
    have h1 := c.2 i hi
    have h2 : P * (N + h * M + 1) ≡ 0 [MOD p i] :=
      Nat.modEq_zero_iff_dvd.2 (Dvd.dvd.mul_right (Finset.dvd_prod_of_mem p hi) _)
    simpa using h1.add h2
  have hnN : N ≤ n := by
    have : N + h * M + 1 ≤ P * (N + h * M + 1) := Nat.le_mul_of_pos_left _ hP
    omega
  obtain ⟨s₀, hs₀, hs₀A, hsum⟩ := hN n hnN
  refine ⟨s₀.filter (· ∈ U), ?_, fun y hy => (Multiset.mem_filter.1 hy).2, ?_⟩
  · -- some term lies outside the union
    have hlt : card (s₀.filter (· ∈ U)) < card s₀ := by
      apply lt_of_le_of_ne (Multiset.card_le_card (Multiset.filter_le _ _))
      intro heq
      have hall : s₀.filter (· ∈ U) = s₀ := Multiset.eq_of_le_of_card_le
        (Multiset.filter_le _ _) heq.ge
      have hb : s₀.sum ≤ card s₀ • M := Multiset.sum_le_card_nsmul s₀ M (fun y hy => by
        rw [← hall] at hy
        exact Finset.le_sup (f := id) (Multiset.mem_filter.1 hy).2)
      rw [hs₀, smul_eq_mul, hsum] at hb
      have : h * M + 1 ≤ P * (N + h * M + 1) := by
        have := Nat.le_mul_of_pos_left (N + h * M + 1) hP
        omega
      omega
    omega
  · intro i hi
    have : NeZero (p i) := ⟨hp0 i hi⟩
    have hcast : (n : ZMod (p i)) = h * a₀ + x i := by
      have := (ZMod.natCast_eq_natCast_iff _ _ _).2 (hn i hi)
      simpa using this
    have hsplit := Multiset.filter_add_not (· ∈ U) s₀
    have hrest : ((s₀.filter (fun y => ¬ y ∈ U)).map (fun y : ℕ => (y : ZMod (p i)) - (a₀ : ZMod (p i)))).sum
        = 0 := by
      apply Multiset.sum_eq_zero
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
      obtain ⟨hy1, hy2⟩ := Multiset.mem_filter.1 hy
      have hyY : y ∉ Y i := fun h => hy2 (Finset.mem_biUnion.2 ⟨i, hi, h⟩)
      rw [cast_eq_of_witness (hw i hi) ⟨ha₀, ha₀U i hi⟩ ⟨hs₀A y hy1, hyY⟩, sub_self]
    have htot : (s₀.map (fun y : ℕ => (y : ZMod (p i)) - (a₀ : ZMod (p i)))).sum = x i := by
      rw [Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate, hs₀]
      have : (s₀.map (fun y : ℕ => (y : ZMod (p i)))).sum = (n : ZMod (p i)) := by
        rw [← hsum, Nat.cast_multiset_sum]
      rw [this, hcast]
      simp
    rw [← hsplit, Multiset.map_add, Multiset.sum_add, hrest, add_zero] at htot
    exact htot

end Rep

end HegartyEssentialSubsets
