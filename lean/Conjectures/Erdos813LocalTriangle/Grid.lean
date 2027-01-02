import Conjectures.Erdos813LocalTriangle.Center
import Mathlib.Data.Finset.Interval
import Mathlib.Analysis.Real.Sqrt

/-!
# The square sum over long rows at one center

This file proves estimate (9) of the weighted proof, which contains estimate (3) of the
two-threshold proof. The written proof thins the array of labels at random. Here the columns are
processed one at a time and an independent set is extended greedily. Separating rows from columns
is done by averaging over all vertex subsets.
-/

open Finset Classical

noncomputable section

namespace Erdos813LocalTriangle

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {A : ℕ}

omit [Fintype V] in
/-- Greedy extension over columns `C w`. Every chosen vertex `z` remembers its column `o z`. -/
theorem greedy_columns (G : SimpleGraph V) (C : V → Finset V) (K : V → ℝ) (hK : ∀ w, 0 < K w)
    (hC : ∀ w, ∀ T ⊆ C w, ∃ J ⊆ T, Ind G J ∧ (#T : ℝ) ≤ #J * K w) (Q : Finset V) :
    ∃ (J : Finset V) (o : V → V), Ind G J ∧ (∀ z ∈ J, o z ∈ Q ∧ z ∈ C (o z)) ∧
      ∑ w ∈ Q, (#(C w) : ℝ) / K w ≤ #J + ∑ z ∈ J, ∑ w ∈ Q.filter (· ≠ o z),
        (#((C w).filter fun y => y = z ∨ G.Adj z y) : ℝ) / K w := by
  induction Q using Finset.induction_on with
  | empty => exact ⟨∅, id, by simp [Ind], by simp, by simp⟩
  | insert w Q hw ih =>
  obtain ⟨J, o, hJ, ho, hs⟩ := ih
  set N := (C w).filter fun y => ∃ z ∈ J, y = z ∨ G.Adj z y with hN
  obtain ⟨J', hJ'T, hJ'i, hJ'c⟩ := hC w (C w \ N) sdiff_subset
  have hJ'n : ∀ y ∈ J', ∀ z ∈ J, y ≠ z ∧ ¬ G.Adj z y := by
    intro y hy z hz
    have := mem_sdiff.1 (hJ'T hy)
    rw [hN, mem_filter, not_and] at this
    have := this.2 this.1
    exact ⟨fun e => this ⟨z, hz, Or.inl e⟩, fun e => this ⟨z, hz, Or.inr e⟩⟩
  have hdis : Disjoint J J' := disjoint_left.2 fun y hy hy' => (hJ'n y hy' y hy).1 rfl
  let o' : V → V := fun z => if z ∈ J then o z else w
  have o1 : ∀ z ∈ J, o' z = o z := fun z hz => by simp [o', hz]
  have o2 : ∀ z ∈ J', o' z = w := fun z hz => by simp [o', disjoint_right.1 hdis hz]
  refine ⟨J ∪ J', o', ?_, ?_, ?_⟩
  · intro x hx y hy
    rcases mem_union.1 hx with h | h <;> rcases mem_union.1 hy with h' | h'
    · exact hJ x h y h'
    · exact (hJ'n y h' x h).2
    · exact fun e => (hJ'n x h y h').2 e.symm
    · exact hJ'i x h y h'
  · intro z hz
    rcases mem_union.1 hz with h | h
    · rw [o1 z h]; exact ⟨mem_insert_of_mem (ho z h).1, (ho z h).2⟩
    · rw [o2 z h]; exact ⟨mem_insert_self _ _, (mem_sdiff.1 (hJ'T h)).1⟩
  · have hNle : (#N : ℝ) ≤ ∑ z ∈ J, (#((C w).filter fun y => y = z ∨ G.Adj z y) : ℝ) := by
      have : N ⊆ J.biUnion fun z => (C w).filter fun y => y = z ∨ G.Adj z y := by
        intro y hy
        obtain ⟨h1, z, hz, h2⟩ := mem_filter.1 hy
        exact mem_biUnion.2 ⟨z, hz, mem_filter.2 ⟨h1, h2⟩⟩
      exact_mod_cast (card_le_card this).trans card_biUnion_le
    have hcw : (#(C w) : ℝ) / K w ≤ #J' +
        ∑ z ∈ J, (#((C w).filter fun y => y = z ∨ G.Adj z y) : ℝ) / K w := by
      rw [← sum_div, ← sub_le_iff_le_add, ← sub_div, div_le_iff₀ (hK w)]
      have : (#(C w) : ℝ) = #(C w \ N) + #N := by
        rw [← Nat.cast_add, card_sdiff_add_card_eq_card (filter_subset _ _)]
      linarith
    have h1 : ∀ z ∈ J, ∑ x ∈ (insert w Q).filter (· ≠ o' z),
        (#((C x).filter fun y => y = z ∨ G.Adj z y) : ℝ) / K x =
        (#((C w).filter fun y => y = z ∨ G.Adj z y) : ℝ) / K w +
        ∑ x ∈ Q.filter (· ≠ o z), (#((C x).filter fun y => y = z ∨ G.Adj z y) : ℝ) / K x := by
      intro z hz
      have hne : w ≠ o z := fun e => hw (e ▸ (ho z hz).1)
      rw [o1 z hz, filter_insert, ite_eq_left hne, sum_insert (by simp [hw])]
    have h2 : 0 ≤ ∑ z ∈ J', ∑ x ∈ (insert w Q).filter (· ≠ o' z),
        (#((C x).filter fun y => y = z ∨ G.Adj z y) : ℝ) / K x :=
      sum_nonneg fun z _ => sum_nonneg fun x _ => div_nonneg (Nat.cast_nonneg _) (hK x).le
    rw [sum_insert hw, sum_union hdis, sum_congr rfl h1, sum_add_distrib,
      card_union_of_disjoint hdis, Nat.cast_add]
    linarith

/-- Averaging over the vertex subsets that contain the row and avoid the columns. -/
theorem average_subsets (x : V → V → ℕ) (hx : ∀ u, x u u = 0) (F : ℕ)
    (h : ∀ R : Finset V, ∑ u ∈ R, (∑ w ∈ Rᶜ, x u w) ^ 2 ≤ F) :
    ∑ u, (∑ w, x u w) ^ 2 ≤ 8 * F := by
  have h1 : ∑ R : Finset V, ∑ u ∈ R, (∑ w ∈ Rᶜ, x u w) ^ 2 ≤ 2 ^ Fintype.card V * F := by
    refine (sum_le_sum fun R _ => h R).trans ?_
    simp
  have h2 : 2 ^ Fintype.card V * ∑ u, (∑ w, x u w) ^ 2 ≤
      8 * ∑ R : Finset V, ∑ u ∈ R, (∑ w ∈ Rᶜ, x u w) ^ 2 := by
    have e : ∑ R : Finset V, ∑ u ∈ R, (∑ w ∈ Rᶜ, x u w) ^ 2 =
        ∑ u, ∑ w, ∑ w', x u w * x u w' *
          #(univ.filter fun R : Finset V => u ∈ R ∧ w ∉ R ∧ w' ∉ R) := by
      have e1 : ∀ R : Finset V, ∑ u ∈ R, (∑ w ∈ Rᶜ, x u w) ^ 2 =
          ∑ u, ∑ w, ∑ w', if u ∈ R ∧ w ∉ R ∧ w' ∉ R then x u w * x u w' else 0 := by
        intro R
        rw [← sum_filter_add_sum_filter_not univ (· ∈ R)]
        rw [sum_eq_zero (s := univ.filter (· ∉ R))
          (fun u hu => by simp [(mem_filter.1 hu).2]), add_zero]
        refine sum_congr (by ext; simp) fun u hu => ?_
        have hu : u ∈ R := by simpa using hu
        have e0 : ∑ w ∈ Rᶜ, x u w = ∑ w, if w ∉ R then x u w else 0 := by
          rw [← sum_filter]; exact sum_congr (by ext; simp) fun _ _ => rfl
        rw [e0, pow_two, sum_mul_sum]
        refine sum_congr rfl fun w _ => sum_congr rfl fun w' _ => ?_
        by_cases a : w ∈ R <;> by_cases b : w' ∈ R <;> simp [a, b, hu]
      rw [sum_congr rfl fun R _ => e1 R, sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun w' _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    rw [e, mul_sum, mul_sum]
    refine sum_le_sum fun u _ => ?_
    rw [pow_two, sum_mul_sum, mul_sum, mul_sum]
    refine sum_le_sum fun w _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun w' _ => ?_
    by_cases hw : w = u
    · simp [hw, hx]
    by_cases hw' : w' = u
    · simp [hw', hx]
    have hc : 2 ^ Fintype.card V ≤
        8 * #(univ.filter fun R : Finset V => u ∈ R ∧ w ∉ R ∧ w' ∉ R) := by
      have hs : (univ.filter fun R : Finset V => u ∈ R ∧ w ∉ R ∧ w' ∉ R) =
          Icc {u} (univ \ {w, w'}) := by
        ext R
        simp only [mem_filter, mem_univ, true_and, mem_Icc, singleton_subset_iff]
        refine and_congr_right fun _ => ⟨fun h y hy => ?_, fun h => ⟨fun a => ?_, fun a => ?_⟩⟩
        · simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
          exact ⟨fun e => h.1 (e ▸ hy), fun e => h.2 (e ▸ hy)⟩
        · simpa using h a
        · simpa using h a
      rw [hs, card_Icc_finset (by simpa [eq_comm] using ⟨Ne.symm hw, Ne.symm hw'⟩),
        card_sdiff_of_subset (subset_univ _), card_univ, card_singleton]
      have h2 : #({w, w'} : Finset V) ≤ 2 := card_le_two
      calc 2 ^ Fintype.card V ≤ 2 ^ (3 + (Fintype.card V - #({w, w'} : Finset V) - 1)) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = _ := by rw [pow_add]; norm_num
    calc _ = x u w * x u w' * 2 ^ Fintype.card V := by ring
      _ ≤ x u w * x u w' *
          (8 * #(univ.filter fun R : Finset V => u ∈ R ∧ w ∉ R ∧ w' ∉ R)) := by gcongr
      _ = _ := by ring
  have h3 : 2 ^ Fintype.card V * ∑ u, (∑ w, x u w) ^ 2 ≤ 2 ^ Fintype.card V * (8 * F) := by
    calc _ ≤ _ := h2
      _ ≤ 8 * (2 ^ Fintype.card V * F) := by gcongr
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left h3 (by positivity)

end Erdos813LocalTriangle
