import Conjectures.NonpowerWordCutBounds

/-! Two simultaneous cuts can keep the piece of common length. If only
one side cuts, compare it against the unchanged partition on the other side. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

def cutGap (F G : RankTest) (m x y : Parts) (a z : ℝ) :=
  cutTest F (m+x) a z - G (orderedParts (m+y))

variable {m x y : Parts} {k : ℕ} {t δ a b z : ℝ} {F G : RankTest}

theorem continuous_cutGap (F G : RankTest) (m x y : Parts) (a : ℝ) :
    Continuous (cutGap F G m x y a) :=
  (continuous_cutTest F (m+x) a).sub continuous_const

theorem cutGap_integral (F G : RankTest) (m x y : Parts) (a : ℝ) :
    (∫ z in (0 : ℝ)..a, cutGap F G m x y a z) =
      cutSum F (m+x) a - a * G (orderedParts (m+y)) := by
  unfold cutGap cutSum
  rw [intervalIntegral.integral_sub ((continuous_cutTest F _ _).intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem Matched.cut (h : Matched m x y) (ha : a ∈ x) (hz : z ∈ Set.Icc 0 a) :
    Matched m (partsSplit x a z) y := by
  have he := partsSplit_sum ha z
  exact ⟨h.common,((h.left.erase a).cons (sub_nonneg.mpr hz.2)).cons hz.1,h.right,
    by rw [he,h.total],he.trans h.equal⟩

theorem Controls.cut (h : Controls k t F G) (hm : Matched m x y) (ha : a ∈ x)
    (hz : z ∈ Set.Icc 0 a) :
    cutGap F G m x y a z ≤ baseCount k x y + 1 - discount t (partsSplit x a z) y := by
  rw [cutGap,cutTest_eq F (hm.common.add hm.left) hz.2,partsSplit_internal _ _ ha]
  have he := h _ _ _ (hm.cut ha hz)
  rw [countCost,baseCount] at he
  rw [baseCount]
  linarith only [truncatedCount_split k ha hz.1,he]

theorem Controls.cut_basic (h : Controls k t F G) (hm : Matched m x y) (ha : a ∈ x)
    (hz : z ∈ Set.Icc 0 a) : cutGap F G m x y a z ≤ baseCount k x y + 1 :=
  (h.cut hm ha hz).trans (sub_le_self _ (by unfold discount; split <;> positivity))

theorem Matched.paired_cut (h : Matched m x y) (ha : a ∈ x) (hb : b ∈ y)
    (hz : z ∈ Set.Icc 0 a) (hz' : z ≤ b) :
    Matched (z ::ₘ m) ((a-z) ::ₘ x.erase a) ((b-z) ::ₘ y.erase b) := by
  refine ⟨h.common.cons hz.1,(h.left.erase a).cons (sub_nonneg.mpr hz.2),
    (h.right.erase b).cons (sub_nonneg.mpr hz'),?_,?_⟩
  · rw [Multiset.sum_cons,Multiset.sum_cons,erase_total ha]
    linarith [h.total]
  rw [Multiset.sum_cons,Multiset.sum_cons,erase_total ha,erase_total hb,h.equal]
  ring

theorem Controls.paired_cut (h : Controls k t F G) (hm : Matched m x y)
    (ha : a ∈ x) (hb : b ∈ y) (hz : z ∈ Set.Icc 0 a) (hz' : z ≤ b) :
    cutGap F G m x y a z + cutGap (-G) (-F) m y x b z ≤ 2 * baseCount k x y := by
  have he := h.base (hm.paired_cut ha hb hz hz')
  rw [baseCount,truncatedCount_cons,truncatedCount_cons,truncatedCount_erase k ha,
    truncatedCount_erase k hb] at he
  have h0 := h.base hm
  rw [baseCount] at h0
  rw [cutGap,cutGap,cutTest_eq F (hm.common.add hm.left) hz.2,
    cutTest_eq (-G) (hm.common.add hm.right) hz',partsSplit_shared _ _ ha,
    partsSplit_shared _ _ hb,baseCount]
  simp only [BoundedContinuousFunction.neg_apply]
  linarith only [h0,he,countWeight_mono k (sub_le_self a hz.1),
    countWeight_mono k (sub_le_self b hz.1)]


end
end FerayNonpower
