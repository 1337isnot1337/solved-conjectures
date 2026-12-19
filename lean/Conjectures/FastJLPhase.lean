import Conjectures.FastJLScaleLayer

/-! The one-step estimate, in the form used by the recursion on phases. -/
namespace FastJL
open Real
open scoped Classical
noncomputable section

def bound (m b l : ℕ) := allowance m * damping b l
variable {I : Type} [Fintype I] {b p l m : ℕ}

theorem bound_pos (hb : 1 < b) (m l : ℕ) : 0 < bound m b l :=
  mul_pos (by linarith [allowance_ge m]) (damp_pos hb l)

theorem scale_penalty (hb : 1 < b) (hf : floorSize m ≤ (b:ℝ))
    (hp : 0 < l) (hl : l ≤ p) :
    penalty ((b^1024)^p) (width (b^1024) p l) (capSize b p l) m (damping b l)
      ≤ damping b l / 2 :=
  penalty_small (width_pos (grid_big hb) p l)
    ((floorSize_payment _).trans (size_floor hb hp hf)) (size_width b hl) rfl

theorem scale_allowance (hb : 1 < b) (hf : floorSize m ≤ (b:ℝ)) (hp : 0 < l) :
    bothCost m * (bound m b (2*l)+damping b l) ≤ bound m b l := by
  rw [bound,bound,damp_double]
  exact pay_step (damp_pos hb l).le (damp_small hb hp hf)

theorem midpoint_scale (hb : 1 < b) (hp : 0 < l) (hl : l ≤ p) :
    damping b l ^64 * √(capSize b p l:ℝ) ≤
      damping b l * denom (child (b^1024) p l) :=
  enough_layers (hb.le.trans (size_ge hb hp)) (size_compress hb hl)

theorem scale_pair (hb : 1 < b) (hf : floorSize 64 ≤ (b:ℝ))
    (hI : Fintype.card I = (b^1024)^p) (hp : 0 < l) (hl : l ≤ p)
    (L : Layer I (capSize b p l) (damping b l)) (P Q U W : Rotation I) :
    risk (L.PairTest (child (b^1024) p l) (width (b^1024) p l) 64 P Q U W
      (bound 64 b (2*l)) (bound 64 b l)) ≤ damping b l / 2 := by
  have hk := width_pos (grid_big hb) p l
  have hz : 0 < size b l := lt_of_lt_of_le (by omega) (size_ge hb hp)
  have hr : 0 < capSize b p l := mul_pos hk (pow_pos hz _)
  have h := L.pay_both hr (damp_pos hb _).le (bound_pos hb 64 (2*l)).le
    (midpoint_scale hb hp hl) hk (child_le (grid_big hb) _ _)
    ((width_le (grid_big hb) _ _).trans_eq hI.symm) P Q U W
  rw [hI] at h
  refine risk.slant (h.trans (scale_penalty hb hf hp hl)) ?_
  intro w hw ht
  exact (hw ht).mono le_rfl (scale_allowance hb hf hp)

end
end FastJL
