import Conjectures.NonpowerWordStrictCuts

/-! Two hits among the common parts leave the unmatched lists unchanged.
A merger removes two different copies, also when their sizes coincide. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {m x y : Parts} {k : ℕ} {t a b : ℝ} {F G : RankTest}

theorem partsJoin_sum (ha : a ∈ x) (hb : b ∈ x.erase a) :
    (partsJoin x a b).sum = x.sum := by
  rw [partsJoin,Multiset.sum_cons,erase_total hb,erase_total ha]
  ring

theorem NonnegativeParts.join (h : NonnegativeParts x) (ha : a ∈ x) (hb : b ∈ x.erase a) :
    NonnegativeParts (partsJoin x a b) :=
  ((h.erase a).erase b).cons (add_nonneg (h a ha) (h.erase a b hb))

theorem Matched.change_common (h : Matched m x y) {n : Parts} (hn : NonnegativeParts n)
    (he : n.sum = m.sum) : Matched n x y :=
  ⟨hn,h.left,h.right,by rw [he,h.total],h.equal⟩

theorem Controls.common_cut (h : Controls k t F G) (hm : Matched m x y) (ha : a ∈ m) :
    cutSum F (x+m) a - cutSum G (y+m) a ≤ a * baseCount k x y := by
  have hF := continuous_cutTest F (x+m) a
  have hG := continuous_cutTest G (y+m) a
  have hu (z : ℝ) (hz : z ∈ Set.Icc 0 a) :
      cutTest F (x+m) a z - cutTest G (y+m) a z ≤ baseCount k x y := by
    rw [cutTest_eq F (hm.left.add hm.common) hz.2,cutTest_eq G (hm.right.add hm.common) hz.2,
      partsSplit_internal _ _ ha,partsSplit_internal _ _ ha,
      add_comm x,add_comm y]
    exact h.base (hm.change_common (((hm.common.erase a).cons
      (sub_nonneg.mpr hz.2)).cons hz.1) (partsSplit_sum ha z))
  have hc : Continuous (fun z => cutTest F (x+m) a z - cutTest G (y+m) a z) := hF.sub hG
  have he := integral_ceiling hc (hm.common a ha) hu
  rwa [intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _),
    sub_zero] at he

theorem Controls.common_row (h : Controls k t F G) (hm : Matched m x y) (ha : a ∈ m) :
    insideRow F x m a - insideRow G y m a ≤ m.sum * baseCount k x y := by
  have hl (b : ℝ) (hb : b ∈ m.erase a) :
      joinTest F (x+m) a b - joinTest G (y+m) a b ≤ baseCount k x y := by
    rw [joinTest,joinTest,partsJoin_internal _ _ ha hb,partsJoin_internal _ _ ha hb,
      add_comm x,add_comm y]
    exact h.base (hm.change_common (hm.common.join ha hb) (partsJoin_sum ha hb))
  have hi := hit_mono (hm.common.erase a)
    (f := fun b => joinTest F (x+m) a b - joinTest G (y+m) a b)
    (g := fun _ => baseCount k x y) hl
  rw [hit_sub,hit_const,erase_total ha] at hi
  unfold insideRow
  linarith only [hi,h.common_cut hm ha]

theorem Controls.common_bound (h : Controls k t F G) (hm : Matched m x y) :
    inside F x m - inside G y m ≤ m.sum ^ 2 * baseCount k x y := by
  have hi := hit_mono hm.common (f := fun a => insideRow F x m a - insideRow G y m a)
    (g := fun _ => m.sum * baseCount k x y) (fun _ ha => h.common_row hm ha)
  rw [hit_sub,hit_const,← mul_assoc,← sq] at hi
  exact hi


end
end FerayNonpower
