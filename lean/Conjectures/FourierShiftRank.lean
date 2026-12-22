import Conjectures.FourierShiftPair
import Conjectures.FourierShiftKL

/-! Insert shifts one at a time. Each increase in rank costs at least
half a bit of the initial entropy. -/

namespace FourierDim.Info
open Finset Real Module
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] {p : G → ℝ}

namespace Shift

theorem cost (hp : Law p) (S : Finset G)
    (near : ∀ d ∈ S, tv p (fun x => p (x+d)) ≤ 1/2) :
    (finrank (ZMod 2) (Submodule.span (ZMod 2) (S : Set G)):ℝ) * (log 2/2) ≤
      potential p (Submodule.span (ZMod 2) (S : Set G)) - potential p ⊥ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [coe_empty,Submodule.span_empty,finrank_bot,Nat.cast_zero,zero_mul,sub_self]
  | @insert d S _ ih =>
    have old := ih (fun z hz => near z (mem_insert_of_mem hz))
    rw [coe_insert]
    by_cases h : d ∈ Submodule.span (ZMod 2) (S : Set G)
    · rw [Submodule.span_insert_eq_span h]
      exact old
    let D := Submodule.span (ZMod 2) (S : Set G)
    let E := D ⊔ Submodule.span (ZMod 2) {d}
    have hd : d ∈ E := Submodule.mem_sup_right (Submodule.subset_span (by simp))
    have gain := step_half hp (show D ≤ E from le_sup_left) h hd (near d (mem_insert_self _ _))
    rw [Submodule.span_insert,sup_comm,Submodule.finrank_sup_span_singleton h]
    push_cast
    change log 2 / 2 ≤ potential p
      (Submodule.span (ZMod 2) (S : Set G) ⊔ Submodule.span (ZMod 2) {d}) -
      potential p (Submodule.span (ZMod 2) (S : Set G)) at gain
    linarith only [old,gain]

end Shift

theorem shift_rank (hp : Law p) (S : Finset G)
    (near : ∀ d ∈ S, tv p (fun x => p (x+d)) ≤ 1/2) :
    (finrank (ZMod 2) (Submodule.span (ZMod 2) (S : Set G)):ℝ) ≤
      2 * log ((univ.filter fun x => 0 < p x).card:ℝ) / log 2 := by
  apply (le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr
  linarith only [Shift.cost hp S near,Shift.initial hp,
    Shift.potential_le hp (Submodule.span (ZMod 2) (S : Set G))]

end
end FourierDim.Info
