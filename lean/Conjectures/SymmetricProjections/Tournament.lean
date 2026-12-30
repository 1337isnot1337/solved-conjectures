import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The linear equations on the simplex

`Coeff.zero_of_zero` and `Coeff.zero_of_tour` are the algebraic part of the proof that the symmetry
groups of the equators cannot be finite. The number `ε i l` is zero for all pairs, or it is `1` or
`-1` according to an orientation of the pairs (a tournament). In both cases the linear equations
force all coefficients `β i j l` to be zero.
-/

set_option linter.unusedSectionVars false

namespace SymmetricProjections

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The equations between the coefficients `β`. -/
def Eqs (ε : ι → ι → ℝ) (β : ι → ι → ι → ℝ) : Prop :=
  ∀ (ν : ι → ℝ) (j k : ι), ∃ α : ι → ℝ, ∀ i l, i ≠ l → i ≠ j → i ≠ k → l ≠ j → l ≠ k →
    (ε i l * α i - (ν i - ν j) * β i j l + (ν i - ν k) * β i k l) +
      (ε l i * α l - (ν l - ν j) * β l j i + (ν l - ν k) * β l k i) = 0

/-- The general properties of the coefficients. -/
structure Coeff (ε : ι → ι → ℝ) (β : ι → ι → ι → ℝ) : Prop where
  anti : ∀ i l, ε i l = -ε l i
  symm : ∀ i j l, β i j l = β i l j
  self : ∀ i j, β i j i = 0
  sum : ∀ i j, ∑ l, β i j l = 0
  esum : ∀ i j, ∑ l, ε i l * β i j l = 0
  inv : ∀ i i', ∃ σ : Equiv.Perm ι, σ i = i' ∧ ∀ j l, β i' (σ j) (σ l) = β i j l ∧
    ε i' (σ j) = ε i j
  eqs : Eqs ε β

/-- The orientation of the pairs, with at least three edges in both directions at every point. -/
structure Tour (ε : ι → ι → ℝ) : Prop where
  val : ∀ i l, i ≠ l → ε i l = 1 ∨ ε i l = -1
  inn : ∀ j, 2 < (Finset.univ.filter fun l => ε l j = 1).card
  out : ∀ j, 2 < (Finset.univ.filter fun l => ε j l = 1).card

namespace Coeff

variable {ε : ι → ι → ℝ} {β : ι → ι → ι → ℝ} (h : Coeff ε β)
include h

lemma diag (i : ι) : ε i i = 0 := by linarith [h.anti i i]

lemma neg : Coeff (fun i l => -ε i l) β where
  anti i l := by rw [h.anti i l]
  symm := h.symm
  self := h.self
  sum := h.sum
  esum i j := by simp_rw [neg_mul]; rw [Finset.sum_neg_distrib, h.esum, neg_zero]
  inv i i' := by
    obtain ⟨σ, h1, h2⟩ := h.inv i i'
    exact ⟨σ, h1, fun j l => ⟨(h2 j l).1, by rw [(h2 j l).2]⟩⟩
  eqs ν j k := by
    obtain ⟨α, hα⟩ := h.eqs ν j k
    exact ⟨fun i => -α i, fun i l h1 h2 h3 h4 h5 => by
      have := hα i l h1 h2 h3 h4 h5
      linarith⟩

/-- The case without an orientation. -/
lemma zero_of_zero (hcard : 4 ≤ Fintype.card ι) (h0 : ∀ i l, ε i l = 0) (i j l : ι) :
    β i j l = 0 := by
  have avoid : ∀ a b c : ι, ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
    intro a b c
    by_contra! hcon
    have : Finset.univ ⊆ ({a, b, c} : Finset ι) := fun d _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra! h1
      exact h1.2.2 (hcon d h1.1 h1.2.1)
    have h1 := Finset.card_le_card this
    rw [Finset.card_univ] at h1
    have := Finset.card_le_three (a := a) (b := b) (c := c)
    omega
  have e1 : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → l ≠ j → l ≠ k → β i j l = β i k l := by
    intro i j k l hij hik hil hlj hlk
    obtain ⟨α, hα⟩ := h.eqs (Pi.single i 1) j k
    have := hα i l hil hij hik hlj hlk
    simp only [h0, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, Pi.single_eq_of_ne hik.symm,
      Pi.single_eq_of_ne hil.symm] at this
    linarith
  have e2 : ∀ i j l, i ≠ j → i ≠ l → l ≠ j → β i j l + β l j i = 0 := by
    intro i j l hij hil hlj
    obtain ⟨k, hki, hkj, hkl⟩ := avoid i j l
    obtain ⟨α, hα⟩ := h.eqs (Pi.single j 1) j k
    have := hα i l hil hij hki.symm hlj hkl.symm
    simp only [h0, Pi.single_eq_same, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hkj,
      Pi.single_eq_of_ne hlj] at this
    linarith
  have off : ∀ i j l, i ≠ j → i ≠ l → l ≠ j → β i j l = 0 := by
    intro i j l hij hil hlj
    obtain ⟨k, hki, hkj, hkl⟩ := avoid i j l
    -- `β i a b` depends only on `i`
    have f1 := e1 i j k l hij hki.symm hil hlj hkl.symm
    have f2 := e1 i l j k hil hij hki.symm hkl hkj
    have f3 := e1 l j k i hlj hkl.symm hil.symm hij hki.symm
    have f4 := e1 l i j k hil.symm hlj hkl.symm hki hkj
    have f5 := e1 j l i k hlj.symm hij.symm hkj.symm hkl hki
    have f6 := e1 j l k i hlj.symm hkj.symm hij.symm hil hki.symm
    have g1 := e2 i j l hij hil hlj
    have g2 := e2 i l j hil hij hlj.symm
    have g3 := e2 l i j hil.symm hlj hij.symm
    have s1 := h.symm i j l
    have s2 := h.symm l j i
    have s3 := h.symm j l i
    linarith
  rcases eq_or_ne i l with rfl | hil
  · exact h.self i j
  rcases eq_or_ne i j with rfl | hij
  · rw [h.symm]; exact h.self i l
  rcases eq_or_ne l j with rfl | hlj
  · have h1 := h.sum i l
    rwa [Finset.sum_eq_single l (fun m _ hm => ?_) (by simp)] at h1
    rcases eq_or_ne i m with rfl | him
    · exact h.self i l
    · exact off i l m hij him hm
  · exact off i j l hij hil hlj

section Tournament

variable (ht : Tour ε)
include ht

lemma step1 {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) :
    ∃ κ, ∀ l, l ≠ i → l ≠ j → l ≠ k → β i j l - β i k l = ε i l * κ := by
  by_cases hl : ∃ l₀, l₀ ≠ i ∧ l₀ ≠ j ∧ l₀ ≠ k
  · obtain ⟨l₀, h1, h2, h3⟩ := hl
    obtain ⟨α, hα⟩ := h.eqs (Pi.single i 1) j k
    refine ⟨α i - α l₀, fun l hli hlj hlk => ?_⟩
    have a1 := hα i l hli.symm hij hik hlj hlk
    have a2 : α l = α l₀ := by
      rcases eq_or_ne l l₀ with rfl | hne
      · rfl
      have a3 := hα l l₀ hne hlj hlk h2 h3
      simp only [Pi.single_eq_of_ne hij.symm, Pi.single_eq_of_ne hik.symm,
        Pi.single_eq_of_ne hli, Pi.single_eq_of_ne h1] at a3
      rw [h.anti l₀ l] at a3
      rcases ht.val l l₀ hne with h4 | h4 <;> rw [h4] at a3 <;> linarith
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, Pi.single_eq_of_ne hik.symm,
      Pi.single_eq_of_ne hli] at a1
    rw [h.anti l i, a2] at a1
    linarith
  · push Not at hl
    exact ⟨0, fun l h1 h2 h3 => absurd (hl l h1 h2) h3⟩

lemma step2 {i j k l : ι} (hj : ε i j = 1) (hk : ε i k = 1) (hli : l ≠ i) (hlj : l ≠ j)
    (hlk : l ≠ k) : β i j l = β i k l := by
  have hij : i ≠ j := by rintro rfl; rw [h.diag] at hj; norm_num at hj
  have hik : i ≠ k := by rintro rfl; rw [h.diag] at hk; norm_num at hk
  obtain ⟨κ, hκ⟩ := h.step1 ht hij hik
  have h1 : ∑ l, (1 - ε i l) * (β i j l - β i k l) = 0 := by
    have : ∀ l, (1 - ε i l) * (β i j l - β i k l) =
        (β i j l - ε i l * β i j l) - (β i k l - ε i l * β i k l) := fun l => by ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, h.sum, h.sum,
      h.esum, h.esum]
    ring
  have h2 : ∀ l, (1 - ε i l) * (β i j l - β i k l) = (1 - ε i l) * ε i l * κ := by
    intro l
    rcases eq_or_ne l i with rfl | h1
    · rw [h.self, h.self, h.diag]; ring
    rcases eq_or_ne l j with rfl | h2
    · rw [hj]; ring
    rcases eq_or_ne l k with rfl | h3
    · rw [hk]; ring
    rw [hκ l h1 h2 h3]; ring
  simp_rw [h2] at h1
  rw [← Finset.sum_mul] at h1
  have h3 : ∑ l, (1 - ε i l) * ε i l < 0 := by
    obtain ⟨m, hm⟩ := Finset.card_pos.1 (lt_trans (by norm_num) (ht.inn i))
    have hm' : ε m i = 1 := by simpa using hm
    refine Finset.sum_neg' (fun l _ => ?_) ⟨m, Finset.mem_univ m, ?_⟩
    · rcases eq_or_ne i l with rfl | h1
      · rw [h.diag]; norm_num
      · rcases ht.val i l h1 with h2 | h2 <;> rw [h2] <;> norm_num
    · rw [h.anti, hm']; norm_num
  have h4 : κ = 0 := (mul_eq_zero.1 h1).resolve_left h3.ne
  have := hκ l hli hlj hlk
  rw [h4, mul_zero] at this
  linarith

lemma step3 {i j l : ι} (hj : ε i j = 1) (hl : ε i l = -1) : β i j l = 0 := by
  have hli : l ≠ i := by rintro rfl; rw [h.diag] at hl; norm_num at hl
  have hij : i ≠ j := by rintro rfl; rw [h.diag] at hj; norm_num at hj
  have h1 : ∑ m, (1 + ε i m) * β i l m = 0 := by
    simp_rw [add_mul, one_mul]
    rw [Finset.sum_add_distrib, h.sum, h.esum, add_zero]
  have h2 : ∀ m, (1 + ε i m) * β i l m = (if m = i then 0 else 1 + ε i m) * β i j l := by
    intro m
    split_ifs with hm
    · rw [hm, h.self]; ring
    · rcases ht.val i m (Ne.symm hm) with h3 | h3
      · have : l ≠ m := by rintro rfl; linarith
        have h4 : l ≠ j := by rintro rfl; linarith
        rw [h.symm i l m, h.step2 ht h3 hj hli this h4]
      · rw [h3]; ring
  simp_rw [h2] at h1
  rw [← Finset.sum_mul] at h1
  refine (mul_eq_zero.1 h1).resolve_left (ne_of_gt ?_)
  refine Finset.sum_pos' (fun m _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
  · split_ifs with hm
    · rfl
    · rcases ht.val i m (Ne.symm hm) with h3 | h3 <;> rw [h3] <;> norm_num
  · rw [ite_eq_right hij.symm, hj]; norm_num

lemma step4 (i : ι) : ∃ p, ∀ j l, j ≠ l → ε i j = 1 → ε i l = 1 → β i j l = p := by
  have ne : ∀ {j}, ε i j = 1 → j ≠ i := by
    rintro j hj rfl; rw [h.diag] at hj; norm_num at hj
  by_cases hex : ∃ a b, a ≠ b ∧ ε i a = 1 ∧ ε i b = 1
  · obtain ⟨a, b, hab, ha, hb⟩ := hex
    refine ⟨β i a b, fun j l hjl hj hl => ?_⟩
    rcases eq_or_ne l a with rfl | hla
    · rcases eq_or_ne j b with rfl | hjb
      · exact h.symm _ _ _
      · rw [h.symm i j l, h.step2 ht hl hb (ne hj) hjl hjb, h.symm i b j]
        exact h.step2 ht hj hl (ne hb) hjb.symm hab.symm
    · rw [h.step2 ht hj ha (ne hl) hjl.symm hla, h.symm i a l]
      rcases eq_or_ne l b with rfl | hlb
      · exact h.symm _ _ _
      · rw [h.step2 ht hl hb (ne ha) hla.symm hab, h.symm]
  · push Not at hex
    exact ⟨0, fun j l h1 h2 h3 => absurd h3 (hex j l h1 h2)⟩

/-- The coefficients of two outgoing edges are zero. -/
lemma half {i j l : ι} (hjl : j ≠ l) (hj : ε i j = 1) (hl : ε i l = 1) : β i j l = 0 := by
  choose p hp using h.step4 ht
  have hconst : ∀ a, p a = p i := by
    intro a
    obtain ⟨σ, -, h2⟩ := h.inv i a
    rw [← hp i j l hjl hj hl, ← (h2 j l).1]
    exact (hp a _ _ (σ.injective.ne hjl) (by rw [(h2 j l).2, hj]) (by rw [(h2 l j).2, hl])).symm
  rw [hp i j l hjl hj hl]
  set P := p i
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 (ht.inn i)
  obtain ⟨k, hk⟩ := Finset.card_pos.1 (lt_trans (by norm_num) (ht.out i))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc hk
  have ne : ∀ {j}, ε j i = 1 → j ≠ i := by
    rintro j hj rfl; rw [h.diag] at hj; norm_num at hj
  have nk : ∀ {j}, ε j i = 1 → j ≠ k := by
    rintro j hj rfl; rw [h.anti] at hj; linarith
  have hki : k ≠ i := by rintro rfl; rw [h.diag] at hk; norm_num at hk
  obtain ⟨α, hα⟩ := h.eqs (Pi.single i 1) i k
  have pair : ∀ x y, x ≠ y → ε x i = 1 → ε y i = 1 → ε x y * (α x - α y) + P = 0 := by
    intro x y hxy hx hy
    have a1 := hα x y hxy (ne hx) (nk hx) (ne hy) (nk hy)
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (ne hx), Pi.single_eq_of_ne (ne hy),
      Pi.single_eq_of_ne hki] at a1
    rw [h.anti y x] at a1
    rcases ht.val x y hxy with h1 | h1
    · have b1 := (hp x i y (ne hy).symm hx h1).trans (hconst x)
      have b2 : β y i x = 0 := h.step3 ht hy (by rw [h.anti, h1])
      rw [b1, b2] at a1; linarith
    · have b1 : β y i x = P :=
        (hp y i x (ne hx).symm hy (by rw [h.anti, h1, neg_neg])).trans (hconst y)
      have b2 : β x i y = 0 := h.step3 ht hx h1
      rw [b1, b2] at a1; linarith
  have p1 := pair a b hab ha hb
  have p2 := pair b c hbc hb hc
  have p3 := pair a c hac ha hc
  rcases ht.val a b hab with h1 | h1 <;> rcases ht.val b c hbc with h2 | h2 <;>
    rcases ht.val a c hac with h3 | h3 <;> rw [h1] at p1 <;> rw [h2] at p2 <;> rw [h3] at p3 <;>
    linarith

lemma _root_.SymmetricProjections.Tour.neg : Tour fun i l => -ε i l where
  val i l hil := by
    rcases ht.val i l hil with h1 | h1 <;> rw [h1] <;> norm_num
  inn j := by simp_rw [← h.anti]; exact ht.out j
  out j := by simp_rw [← h.anti]; exact ht.inn j

lemma zero_of_tour (i j l : ι) : β i j l = 0 := by
  have off : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → β i j l = 0 := by
    intro i j l hij hil hjl
    rcases ht.val i j hij with h1 | h1 <;> rcases ht.val i l hil with h2 | h2
    · exact h.half ht hjl h1 h2
    · exact h.step3 ht h1 h2
    · rw [h.symm]; exact h.step3 ht h2 h1
    · exact h.neg.half (Tour.neg h ht) hjl (by rw [h1, neg_neg]) (by rw [h2, neg_neg])
  rcases eq_or_ne i l with rfl | hil
  · exact h.self i j
  rcases eq_or_ne i j with rfl | hij
  · rw [h.symm]; exact h.self i l
  rcases eq_or_ne j l with rfl | hlj
  · have h1 := h.sum i j
    rwa [Finset.sum_eq_single j (fun m _ hm => ?_) (by simp)] at h1
    rcases eq_or_ne i m with rfl | him
    · exact h.self i j
    · exact off i j m hij him hm.symm
  · exact off i j l hij hil hlj

end Tournament

end Coeff

end SymmetricProjections
