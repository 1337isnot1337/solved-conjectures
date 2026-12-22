import Conjectures.MooreSeriesSum
import Conjectures.MooreUniformWeights

/-! The first two antisymmetric terms cancel in a symmetric trace.
The next correction need not cancel for the limiting weights. -/

namespace MooreGap.Uniform
open Finset Filter Real Roots Series MooreGap.Lattice
noncomputable section

def center (t : ℝ) (i : Fin 5) :=
  t*alpha i - weight i + A (alpha i)/t + B (alpha i)/t^2

theorem cancel {f : Fin 5 → ℝ} (h : ∀ i, f i.rev = -f i) : ∑ i, f i = 0 := by
  have eq : ∑ i : Fin 5, f i.rev = ∑ i, f i := Equiv.sum_comp Fin.revPerm f
  simp only [h,sum_neg_distrib] at eq
  linarith only [eq]

theorem sum_center (t : ℝ) (v : Fin 5 → ℝ) (sym : ∀ i, v i = v i.rev) :
    ∑ i, v i * center t i = -(∑ i, v i * weight i) + (∑ i, v i * B (alpha i))/t^2 := by
  have a : ∑ i, v i * (t*alpha i) = 0 := by
    refine cancel (f:=fun i => v i * (t*alpha i)) fun i => ?_
    rw [← sym i,alpha_rev i,mul_neg,mul_neg,neg_neg]
  have b : ∑ i, v i * A (alpha i) = 0 := by
    refine cancel (f:=fun i => v i * A (alpha i)) fun i => ?_
    rw [← sym i,A_rev,mul_neg]
  simp only [center,mul_add,mul_sub,← mul_div_assoc,sum_add_distrib,sum_sub_distrib,a,zero_sub]
  simp only [div_eq_mul_inv,← sum_mul,b,zero_mul,add_zero]

theorem ones (u : Filter ℕ) (t : ℕ → ℝ) :
    Good u t (fun n => center (t n)) 1 := by
  have eq (x : ℝ) : ∑ i, center x i = -1 := by
    simpa only [one_mul,Roots.mass (by decide : 0 < 5),sum_B,zero_div,add_zero] using
      sum_center x (fun _ => 1) (fun _ => rfl)
  refine ⟨1,one_pos,fun _ => -1,?_⟩
  simp only [Int.cast_neg,Int.cast_one,Nat.cast_one,Pi.one_apply,Rat.cast_one,one_mul,eq,
    sub_self,mul_zero]
  exact tendsto_const_nhds

theorem rational (i : Fin 5) : ∃ q : ℚ, weight i = (q:ℝ) := by
  obtain ⟨m,hm⟩ := weight_integral i
  refine ⟨(m:ℚ)/12,?_⟩
  push_cast
  linarith

end
end MooreGap.Uniform
