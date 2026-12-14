import Conjectures.NonpowerWordCutSaving

/-! The joint bound includes intervals on which exactly one side cuts.
Pair the other side with the unchanged state. This is the reason to use
the half-lazy transition for both marginals. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {m x y : Parts} {k : ℕ} {t δ a b : ℝ} {F G : RankTest}

theorem Controls.extra_cut (h : Controls k t F G) (hm : Matched m x y)
    (ht : 0 < t) (ht' : t ≤ 1) (hd : 4*t ≤ δ)
    (ha : a ∈ x) (hb : b ∈ y) (hba : b ≤ a) :
    (∫ z in b..a, cutGap F G m x y a z) ≤
      (a-b)*(baseCount k x y+1) - (rowSaving δ t m x y - 2*(x.sum-a)) := by
  have hc := continuous_cutGap F G m x y a
  have hu (z : ℝ) (hz : z ∈ Set.Icc b a) :=
    h.cut_basic hm ha (show z ∈ Set.Icc 0 a from ⟨(hm.right b hb).trans hz.1,hz.2⟩)
  have he := integral_ceiling hc hba hu
  by_cases hg : x.sum - t < a
  · by_cases hf : far δ m x y
    · obtain ⟨hr,hl⟩ := hm.saving_large ht hd ha hb hg hf
      have hs : x.sum-3*t ≤ x.sum-2*t := by linarith
      have hs' : x.sum-2*t ≤ a := by linarith
      have hi (z : ℝ) (hz : z ∈ Set.Icc (x.sum-3*t) (x.sum-2*t)) :
          cutGap F G m x y a z ≤ baseCount k x y + 1 - t^2 := by
        have hh := h.cut hm ha (show z ∈ Set.Icc 0 a from
          ⟨((hm.right b hb).trans hl).trans hz.1,hz.2.trans hs'⟩)
        rwa [discount,ite_eq_left (hm.spread_split ht hd hf ha hg.le hz)] at hh
      rw [hr]
      linarith only [integral_discount hc hl hs hs' hu hi,hm.left.bound ha]
    have hn : ¬ spread t x y := fun hs => hg.not_ge (hs.2.1 a ha)
    rw [rowSaving,ite_eq_right hn,ite_eq_right hf]
    linarith only [he,hm.left.bound ha]
  linarith only [he,ht,not_lt.mp hg,rowSaving_small δ m x y ht ht']

theorem Controls.cut_gain_ordered (h : Controls k t F G) (hm : Matched m x y)
    (ht : 0 < t) (ht' : t ≤ 1) (hd : 4*t ≤ δ)
    (ha : a ∈ x) (hb : b ∈ y) (hba : b ≤ a) :
    cutSum F (m+x) a - a * G (orderedParts (m+y)) +
      (b * F (orderedParts (m+x)) - cutSum G (m+y) b) ≤
      (a+b) * baseCount k x y + (x.sum-a) + (y.sum-b) - rowSaving δ t m x y := by
  have hc := integral_pair_split (continuous_cutGap F G m x y a)
    (continuous_cutGap (-G) (-F) m y x b) (hm.right b hb)
    (fun z hz => h.paired_cut hm ha hb ⟨hz.1,hz.2.trans hba⟩ hz.2)
    (h.extra_cut hm ht ht' hd ha hb hba)
  have he : cutSum (-G) (m+y) b = -cutSum G (m+y) b := by
    simp only [cutSum,cutTest,BoundedContinuousFunction.neg_apply,intervalIntegral.integral_neg]
  rw [cutGap_integral,cutGap_integral,he,BoundedContinuousFunction.neg_apply] at hc
  linarith only [hc,hm.equal]

theorem Controls.cut_gain (h : Controls k t F G) (hm : Matched m x y)
    (ht : 0 < t) (ht' : t ≤ 1) (hd : 4*t ≤ δ)
    (ha : a ∈ x) (hb : b ∈ y) :
    cutSum F (m+x) a - a * G (orderedParts (m+y)) +
      (b * F (orderedParts (m+x)) - cutSum G (m+y) b) ≤
      (a+b) * baseCount k x y + (x.sum-a) + (y.sum-b) - rowSaving δ t m x y := by
  rcases le_total b a with hle|hle
  · exact h.cut_gain_ordered hm ht ht' hd ha hb hle
  have hi := h.symm.cut_gain_ordered hm.symm ht ht' hd hb ha hle
  rw [baseCount_comm k y x,hm.symm.saving_comm] at hi
  simp only [cutSum,cutTest,BoundedContinuousFunction.neg_apply,intervalIntegral.integral_neg] at hi ⊢
  linarith only [hi]


end
end FerayNonpower
