import Conjectures.CostelloCoordinate

namespace Costello
open Finset
noncomputable section

open Real

def angle (x : ℝ) : ℂ := Circle.exp (2 * π * x)

theorem angle_inj {x y : ℝ} (hx : 0 < x) (hx' : x < 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (he : angle x = angle y) : x = y := by
  obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp (Subtype.ext he)
  have hxy : x = y + (k:ℝ) := by
    apply mul_left_cancel₀ (show 2*π ≠ 0 by positivity)
    rw [hk];ring
  have h0 : (-1:ℝ) < k := by linarith
  have h1 : (k:ℝ) < 1 := by linarith
  have hk0 : (-1:ℤ) < k := by exact_mod_cast h0
  have hk1 : k < (1:ℤ) := by exact_mod_cast h1
  simpa [show k = 0 by omega] using hxy

def Apart (δ c : ℝ) := ∀ x y : ℝ, δ ≤ x → x ≤ 1-δ → 0 ≤ y → y ≤ 1 →
  δ ≤ |x-y| → c ≤ ‖angle x - angle y‖^2

theorem angle_continuous : Continuous angle := by unfold angle;fun_prop

theorem separation {δ : ℝ} (hd : 0 < δ) : ∃ c : ℝ, 0 < c ∧ Apart δ c := by
  let S := (Set.Icc δ (1-δ) ×ˢ Set.Icc (0:ℝ) 1) ∩
    {z : ℝ × ℝ | δ ≤ |z.1-z.2|}
  have hc : IsCompact S := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (continuous_fst.sub continuous_snd).abs)
  let f (z : ℝ × ℝ) := ‖angle z.1-angle z.2‖^2
  have hf : Continuous f := ((angle_continuous.comp continuous_fst).sub
    (angle_continuous.comp continuous_snd)).norm.pow 2
  by_cases h : S.Nonempty
  · obtain ⟨⟨x,y⟩,⟨⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩,he⟩,hm⟩ := hc.exists_isMinOn h hf.continuousOn
    change δ ≤ |x-y| at he
    change x ≤ 1-δ at hx'
    have hmin (z : ℝ × ℝ) (hz : z ∈ S) : f (x,y) ≤ f z := hm hz
    refine ⟨f (x,y),?_,?_⟩
    case refine_2 =>
      intro u v ha hb h0 h1 h'
      change f (x,y) ≤ f (u,v)
      exact hmin (u,v) ⟨⟨⟨ha,hb⟩,h0,h1⟩,h'⟩
    have hn : angle x ≠ angle y := by
      intro hh
      have heq : x = y := angle_inj (hd.trans_le hx) (by linarith) hy hy' hh
      rw [heq,sub_self,abs_zero] at he
      exact hd.not_ge he
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) _
  · exact ⟨1,one_pos,fun u v ha hb h0 h1 h' =>
      (h ⟨(u,v),⟨⟨ha,hb⟩,h0,h1⟩,h'⟩).elim⟩

end
end Costello
