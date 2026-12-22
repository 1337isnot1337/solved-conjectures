import Conjectures.UlamOddAlignQuota
import Conjectures.UlamOddAlignRecurrence

namespace Ulam.Odd.Align
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {d n K k : ℕ} {C t z N μ : ℝ} {A : System (Fin n)}

theorem Scale.eprice (s : Scale d K n C t z N) :
    exp (W d n t z - 1) = (n:ℝ)*log n*z^2/t^(arity d) := by
  rw [← neg_sub,exp_neg,W,s.price,inv_div]

theorem Scale.discount (s : Scale d K n C t z N) (p : 0 < μ)
    (a : Row d n t N A) (m : (A.card:ℝ)*t^(d+1) ≤ 4*C*z^2*n*μ)
    (hk : k = quota d n C t z A.card) (big : 2 ≤ k) :
    log (1+2*(k:ℝ)/μ) ≤ (1+16*C)*W d n t z := by
  have pc := s.cpos
  have pt := s.tpos
  have hl := s.lpos
  have hz := s.zpos
  have pn := s.npos
  have ge : 1 ≤ W d n t z := s.wlo
  have pos : 0 < W d n t z := s.wpos
  have pη := ηpos d s.one
  have pu := a.pos s
  have kb : (k:ℝ) ≤ 2*((A.card:ℝ)*log n/t^d) := by
    have k2 : (2:ℝ) ≤ k := by exact_mod_cast big
    have du : 0 ≤ due d n C t z A.card := by unfold due; positivity
    have c := Nat.ceil_lt_add_one du
    have l : (k:ℝ) ≤ 2*due d n C t z A.card := by
      rw [hk,quota] at k2 ⊢
      linarith only [c,k2]
    refine l.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [due,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ 1*(A.card:ℝ)*log n*t^d := by gcongr; exact ηle d s.one
      _ = (A.card:ℝ)*log n*(t^d*1) := by ring
      _ ≤ _ := by gcongr
  have f : 2*(k:ℝ)/μ ≤ 16*C*exp (W d n t z - 1) := by
    rw [s.eprice]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left kb
      (by norm_num : (0:ℝ) ≤ 2)) p.le).trans ?_
    rw [show arity d = d+(d+1) by unfold arity; omega,pow_add]
    field_simp
    linarith only [m]
  rw [log_le_iff_le_exp (by positivity)]
  have e := exp_pos (W d n t z - 1)
  calc
    _ ≤ exp (W d n t z - 1) + 16*C*exp (W d n t z - 1) :=
      add_le_add (one_le_exp_iff.mpr (sub_nonneg.mpr ge)) f
    _ = (16*C+1)*exp (W d n t z - 1) := by ring
    _ ≤ exp (16*C) * exp (W d n t z - 1) :=
      mul_le_mul_of_nonneg_right (add_one_le_exp _) e.le
    _ ≤ _ := by
      rw [← exp_add,exp_le_exp]
      nlinarith only [mul_nonneg pc.le (sub_nonneg.mpr ge)]

end
end Ulam.Odd.Align
