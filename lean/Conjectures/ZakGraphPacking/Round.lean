import Conjectures.ZakGraphPacking.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Pairing a set of vertices with vertices of small degree

`round` pairs a prescribed set of free vertices of the first graph, one at a time, with free
vertices of the second graph of degree at most `K`, and controls the weights on both sides.
-/

open Finset

namespace ZakGraphPacking

open SimpleGraph
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {α β : Type*} [Fintype α] [Fintype β]
variable {G : SimpleGraph α} {H : SimpleGraph β} {P Q : Finset (α × β)}

/-- The sum of the degrees of the partners of the paired neighbours of `x`. -/
def wL (G : SimpleGraph α) (H : SimpleGraph β) (P : Finset (α × β)) (x : α) : ℕ :=
  ∑ p ∈ P, if G.Adj p.1 x then H.degree p.2 else 0

/-- The same weight on the side of the second graph. -/
def wR (G : SimpleGraph α) (H : SimpleGraph β) (P : Finset (α × β)) (y : β) : ℕ :=
  ∑ p ∈ P, if H.Adj p.2 y then G.degree p.1 else 0

lemma wL_flip (x : β) : wL H G (flip P) x = wR G H P x := by
  unfold wL wR flip
  rw [sum_map]
  rfl

lemma wR_flip (x : α) : wR H G (flip P) x = wL G H P x := by
  unfold wL wR flip
  rw [sum_map]
  rfl

lemma wL_union (h : Disjoint P Q) (x : α) : wL G H (P ∪ Q) x = wL G H P x + wL G H Q x :=
  sum_union h

lemma wR_union (h : Disjoint P Q) (x : β) : wR G H (P ∪ Q) x = wR G H P x + wR G H Q x :=
  sum_union h

lemma wL_le {K : ℕ} (h : ∀ p ∈ P, H.degree p.2 ≤ K) (x : α) : wL G H P x ≤ K * P.card := by
  rw [mul_comm]
  refine sum_le_card_nsmul _ _ _ fun p hp => ?_
  split_ifs
  · exact h p hp
  · exact Nat.zero_le _

/-- The vertices which would clash if paired with `x` number at most the weight of `x`. -/
lemma card_clash_le (x : α) :
    (univ.filter fun y => ∃ p ∈ P, G.Adj p.1 x ∧ H.Adj p.2 y).card ≤ wL G H P x := by
  have h1 : (univ.filter fun y => ∃ p ∈ P, G.Adj p.1 x ∧ H.Adj p.2 y) ⊆
      (P.filter fun p => G.Adj p.1 x).biUnion fun p => H.neighborFinset p.2 := by
    intro y hy
    obtain ⟨p, hp, h1, h2⟩ := (mem_filter.mp hy).2
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hp, h1⟩, (mem_neighborFinset _ _ _).mpr h2⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  unfold wL
  rw [sum_filter]
  exact le_of_eq (sum_congr rfl fun p _ => by simp)

/-- At most `D` vertices have degree more than `K` when the degree sum is less than
`(K + 1) (D + 1)`. -/
lemma card_high_le {K D S : ℕ} (hS : ∑ y, H.degree y ≤ S) (h : S < (K + 1) * (D + 1)) :
    (univ.filter fun y => K < H.degree y).card ≤ D := by
  by_contra hc
  push Not at hc
  have h1 : (univ.filter fun y => K < H.degree y).card * (K + 1) ≤ ∑ y, H.degree y := by
    rw [← smul_eq_mul]
    exact (card_nsmul_le_sum _ _ _ fun y hy => (mem_filter.mp hy).2).trans
      (sum_le_sum_of_subset (filter_subset _ _))
  have h2 : (D + 1) * (K + 1) ≤ (univ.filter fun y => K < H.degree y).card * (K + 1) :=
    Nat.mul_le_mul_right _ hc
  rw [mul_comm] at h2
  omega

lemma sum_wR (h : IsPP G H P) {K S : ℕ} (hK : ∀ p ∈ P, H.degree p.2 ≤ K)
    (hS : ∑ x, G.degree x ≤ S) : ∑ y, wR G H P y ≤ K * S := by
  unfold wR
  rw [sum_comm]
  have h1 : ∀ p ∈ P, (∑ y, if H.Adj p.2 y then G.degree p.1 else 0) ≤ K * G.degree p.1 := by
    intro p hp
    rw [← sum_filter, sum_const, smul_eq_mul]
    refine Nat.mul_le_mul_right _ (le_trans (le_of_eq ?_) (hK p hp))
    rw [← card_neighborFinset_eq_degree]
    congr 1; ext; simp
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  refine Nat.mul_le_mul_left _ (le_trans ?_ hS)
  have h2 : ∑ p ∈ P, G.degree p.1 = ∑ x ∈ P.image Prod.fst, G.degree x := by
    rw [sum_image fun p hp q hq e => h.fst_inj p hp q hq e]
  rw [h2]
  exact sum_le_sum_of_subset (subset_univ _)

lemma IsPP.mono (h : IsPP G H P) (hQ : Q ⊆ P) : IsPP G H Q :=
  ⟨fun p hp q hq => h.1 p (hQ hp) q (hQ hq), fun p hp q hq => h.2 p (hQ hp) q (hQ hq),
    fun p hp q hq => h.3 p (hQ hp) q (hQ hq)⟩

/-- Numerical requirements of one round: `n` vertices, `A` exclusions by weight or prescription,
`k` new pairs, `m` old ones, `D` high degrees and `B` heavy vertices. -/
structure RoundNum (n S A k m K σ Δ D B : ℕ) : Prop where
  high : S < (K + 1) * (D + 1)
  heavy : K * S < σ * (B + 1)
  room : A + K * k + m + k + D + B * Δ < n

lemma round (h0 : IsPP G H P) {X : Finset α} (hX : X ⊆ freeL P) (F : α → Finset β)
    {S A K σ Δ D B : ℕ} (num : RoundNum (Fintype.card β) S A X.card P.card K σ Δ D B)
    (hSG : ∑ x, G.degree x ≤ S) (hSH : ∑ y, H.degree y ≤ S)
    (hw : ∀ x ∈ X, wL G H P x + (F x).card ≤ A)
    (hG : ∀ x ∈ X, G.degree x ≤ Δ) (hH : ∀ y ∈ freeR P, H.degree y ≤ Δ) :
    ∃ Q, Disjoint P Q ∧ IsPP G H (P ∪ Q) ∧ Q.image Prod.fst = X ∧ Q.card = X.card ∧
      (∀ p ∈ Q, H.degree p.2 ≤ K ∧ p.2 ∉ F p.1) ∧
      ∀ y ∈ freeR (P ∪ Q), wR G H Q y ≤ σ + Δ := by
  suffices h : ∀ X' ⊆ X, ∃ Q, Disjoint P Q ∧ IsPP G H (P ∪ Q) ∧ Q.image Prod.fst = X' ∧
      Q.card = X'.card ∧ (∀ p ∈ Q, H.degree p.2 ≤ K ∧ p.2 ∉ F p.1) ∧
      ∀ y ∈ freeR (P ∪ Q), wR G H Q y ≤ σ + Δ from h X subset_rfl
  intro X'
  induction X' using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨∅, by simp, by simpa using h0, by simp, by simp, by simp, by simp [wR]⟩
  | insert x X' hx ih =>
    intro hsub
    obtain ⟨Q, h1, h2, h3, h4, h5, h6⟩ := ih ((subset_insert _ _).trans hsub)
    have hxX : x ∈ X := hsub (mem_insert_self _ _)
    have hcard : X'.card + 1 ≤ X.card := by
      have := card_le_card hsub
      rwa [card_insert_of_notMem hx] at this
    set heavy := (freeR (P ∪ Q)).filter fun y => σ ≤ wR G H Q y with hheavy
    have hB : heavy.card ≤ B := by
      by_contra hc
      push Not at hc
      have a1 : heavy.card * σ ≤ ∑ y, wR G H Q y := by
        rw [← smul_eq_mul]
        exact (card_nsmul_le_sum _ _ _ fun y hy => (mem_filter.mp hy).2).trans
          (sum_le_sum_of_subset (subset_univ _))
      have a2 := sum_wR (h2.mono subset_union_right) (fun p hp => (h5 p hp).1) hSG
      have a3 : (B + 1) * σ ≤ heavy.card * σ := Nat.mul_le_mul_right _ hc
      have := num.heavy
      rw [mul_comm] at a3
      omega
    set U := (univ.filter fun y => K < H.degree y) with hU
    set C := (univ.filter fun y => ∃ p ∈ P ∪ Q, G.Adj p.1 x ∧ H.Adj p.2 y) with hC
    set N := heavy.biUnion (fun y => H.neighborFinset y) with hN
    set I := (P ∪ Q).image Prod.snd with hI
    have cU : U.card ≤ D := card_high_le hSH num.high
    have cC : C.card ≤ wL G H P x + K * X'.card := by
      refine (card_clash_le x).trans ?_
      rw [wL_union h1, ← h4]
      exact Nat.add_le_add_left (wL_le (fun p hp => (h5 p hp).1) x) _
    have cN : N.card ≤ B * Δ := by
      refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ Δ fun y hy => ?_).trans ?_)
      · rw [card_neighborFinset_eq_degree]
        refine hH y (mem_freeR.mpr fun p hp => ?_)
        exact mem_freeR.mp (mem_filter.mp hy).1 p (mem_union_left _ hp)
      · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hB
    have cI : I.card ≤ P.card + X'.card := by
      refine card_image_le.trans ?_
      rw [card_union_of_disjoint h1, h4]
    have hlt : (U ∪ C ∪ N ∪ I ∪ F x).card < (univ : Finset β).card := by
      have a1 := card_union_le (U ∪ C ∪ N ∪ I) (F x)
      have a2 := card_union_le (U ∪ C ∪ N) I
      have a3 := card_union_le (U ∪ C) N
      have a4 := card_union_le U C
      have a5 := hw x hxX
      have a6 := num.room
      have a7 : K * X'.card ≤ K * X.card := Nat.mul_le_mul_left _ (by omega)
      rw [card_univ]
      omega
    obtain ⟨y, -, hy⟩ := exists_mem_notMem_of_card_lt_card hlt
    simp only [mem_union, not_or] at hy
    obtain ⟨⟨⟨⟨y1, y2⟩, y3⟩, y4⟩, y5⟩ := hy
    have yK : H.degree y ≤ K := by
      by_contra hc
      exact y1 (mem_filter.mpr ⟨mem_univ _, by omega⟩)
    have hxf : x ∈ freeL (P ∪ Q) := by
      rw [mem_freeL]
      intro p hp e
      rcases mem_union.mp hp with hp | hp
      · exact mem_freeL.mp (hX hxX) p hp e
      · exact hx (by rw [← h3, ← e]; exact mem_image_of_mem _ hp)
    have hyf : y ∈ freeR (P ∪ Q) := mem_freeR.mpr fun p hp e =>
      y4 (by rw [← e]; exact mem_image_of_mem _ hp)
    have hnot : (x, y) ∉ P ∪ Q := fun h => mem_freeL.mp hxf _ h rfl
    have hins := h2.insert hxf hyf fun p hp ha ha' =>
      y2 (mem_filter.mpr ⟨mem_univ _, p, hp, ha, ha'⟩)
    have hnQ : (x, y) ∉ Q := fun h => hnot (mem_union_right _ h)
    refine ⟨insert (x, y) Q, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [disjoint_insert_right]
      exact ⟨fun h => hnot (mem_union_left _ h), h1⟩
    · rwa [union_insert]
    · rw [image_insert, h3]
    · rw [card_insert_of_notMem hnQ, card_insert_of_notMem hx, h4]
    · intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · exact ⟨yK, y5⟩
      · exact h5 p hp
    · intro z hz
      rw [union_insert] at hz
      have hz' : z ∈ freeR (P ∪ Q) := mem_freeR.mpr fun p hp =>
        mem_freeR.mp hz p (mem_insert_of_mem hp)
      have e : wR G H (insert (x, y) Q) z =
          (if H.Adj y z then G.degree x else 0) + wR G H Q z := sum_insert hnQ
      rw [e]
      split_ifs with hyz
      · have hl : wR G H Q z < σ := by
          by_contra hc
          exact y3 (mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨hz', by omega⟩,
            (mem_neighborFinset _ _ _).mpr hyz.symm⟩)
        have := hG x hxX
        omega
      · have := h6 z hz'
        omega

end

end ZakGraphPacking
