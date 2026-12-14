import Conjectures.NonpowerWordCommonHits

/-! A common hit followed by a residual hit absorbs the common part.
Each list can gain at most the shortfall of its own selected part. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {m x y : Parts} {k : ℕ} {t a b c : ℝ} {F G : RankTest}

theorem Matched.cross (h : Matched m x y) (ha : a ∈ m) (hb : b ∈ x) (hc : c ∈ y) :
    Matched (m.erase a) ((a+b) ::ₘ x.erase b) ((a+c) ::ₘ y.erase c) := by
  refine ⟨h.common.erase a,(h.left.erase b).cons (add_nonneg (h.common a ha) (h.left b hb)),
    (h.right.erase c).cons (add_nonneg (h.common a ha) (h.right c hc)),?_,?_⟩
  · rw [erase_total ha,Multiset.sum_cons,erase_total hb]
    linarith [h.total]
  rw [Multiset.sum_cons,Multiset.sum_cons,erase_total hb,erase_total hc,h.equal]
  ring

theorem Controls.cross (h : Controls k t F G) (hm : Matched m x y)
    (ha : a ∈ m) (hb : b ∈ x) (hc : c ∈ y) :
    (joinTest F (m+x) a b - shortfall k b) -
      (joinTest G (m+y) a c + shortfall k c) ≤ baseCount k x y := by
  rw [joinTest,joinTest,partsJoin_across ha hb,partsJoin_across ha hc,baseCount,
    shortfall,shortfall]
  have he := h.base (hm.cross ha hb hc)
  rw [baseCount,truncatedCount_cons,truncatedCount_cons,truncatedCount_erase k hb,
    truncatedCount_erase k hc] at he
  linarith only [he,show countWeight k (a+b) ≤ 1 from min_le_left _ _,
    show countWeight k (a+c) ≤ 1 from min_le_left _ _]

theorem Controls.cross_row (h : Controls k t F G) (hm : Matched m x y) (ha : a ∈ m) :
    hit x (joinTest F (m+x) a) - hit y (joinTest G (m+y) a) ≤
      x.sum * baseCount k x y + (countError k x + countError k y) := by
  have hu := hit_pair_le hm.left hm.right hm.equal
    (f := fun b => joinTest F (m+x) a b - shortfall k b)
    (g := fun c => joinTest G (m+y) a c + shortfall k c)
    (c := baseCount k x y) (fun _ hb _ hc => h.cross hm ha hb hc)
  rw [hit_sub,hit_add] at hu
  unfold countError
  linarith only [hu]

theorem Controls.cross_bound (h : Controls k t F G) (hm : Matched m x y) :
    across F m x - across G m y ≤
      m.sum * (x.sum * baseCount k x y + (countError k x + countError k y)) := by
  have he := hit_mono hm.common
    (f := fun a => hit x (joinTest F (m+x) a) - hit y (joinTest G (m+y) a))
    (g := fun _ => x.sum * baseCount k x y + (countError k x + countError k y))
    (fun _ ha => h.cross_row hm ha)
  rw [hit_sub,hit_const] at he
  exact he


end
end FerayNonpower
