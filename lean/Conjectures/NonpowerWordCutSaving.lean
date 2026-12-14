import Conjectures.NonpowerWordMatchedCuts

/-! When both sides are spread out, every first hit leaves mass for a
merger. When the ranks are far apart, a dominant hit can instead use an
interval of cuts to obtain the discount at the next state. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

def rowSaving (δ t : ℝ) (m x y : Parts) :=
  if spread t x y then t else if far δ m x y then t^3 else 0

variable {m x y : Parts} {δ t a b : ℝ}

theorem Matched.saving_comm (hm : Matched m x y) :
    rowSaving δ t m x y = rowSaving δ t m y x := by
  rw [rowSaving,rowSaving,hm.spread_comm,far_comm δ m x y]

theorem rowSaving_small (δ : ℝ) (m x y : Parts) (ht : 0 < t) (ht' : t ≤ 1) :
    rowSaving δ t m x y ≤ t := by
  have he : t^3 ≤ t := pow_le_of_le_one ht.le ht' (by decide)
  unfold rowSaving
  split
  · exact le_rfl
  split
  · exact he
  exact ht.le

theorem Matched.saving_total (hm : Matched m x y) (ht : 0 < t) (ht' : t ≤ 1) (hd : 4*t ≤ δ) :
    2 * discount t x y + 2 * comparisonLoss δ (t^4) (orderedParts (m+x)) (orderedParts (m+y)) ≤
      x.sum * rowSaving δ t m x y := by
  have h4 : t^4 ≤ t^2 := by
    rw [show 4 = 2 * 2 from rfl,pow_mul]
    exact pow_le_of_le_one (sq_nonneg _) (pow_le_one₀ ht.le ht') (by decide)
  by_cases h : spread t x y
  · rw [discount,ite_eq_left h,rowSaving,ite_eq_left h]
    have hu := mul_le_mul_of_nonneg_right h.1 ht.le
    unfold comparisonLoss
    split <;> nlinarith
  rw [discount,ite_eq_right h,rowSaving,ite_eq_right h]
  by_cases hf : far δ m x y
  · have hu := mul_le_mul_of_nonneg_right
      (hd.trans (hm.far_mass (by linarith) hf).le) (show 0 ≤ t^3 by positivity)
    rw [ite_eq_left hf,comparisonLoss,ite_eq_right hf]
    nlinarith [show 0 ≤ t^4 by positivity]
  have hn := not_not.mp (show ¬ ¬ ∀ i, |orderedParts (m+x) i - orderedParts (m+y) i| ≤ δ from hf)
  rw [ite_eq_right hf,comparisonLoss,ite_eq_left hn]
  simp

theorem Matched.saving_large (hm : Matched m x y) (ht : 0 < t) (hd : 4*t ≤ δ)
    (ha : a ∈ x) (hb : b ∈ y) (hg : x.sum - t < a) (hf : far δ m x y) :
    rowSaving δ t m x y = t^3 ∧ b ≤ x.sum - 3*t := by
  have hn : ¬ spread t x y := fun h => hg.not_ge (h.2.1 a ha)
  rw [rowSaving,ite_eq_right hn,ite_eq_left hf]
  have hl := hm.far_pair (by linarith) hf ha hb (by linarith)
  exact ⟨rfl,by linarith [hm.equal]⟩


end
end FerayNonpower
