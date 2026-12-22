import Conjectures.MooreFifthBound
import Conjectures.MooreNonlinearFinal
import Conjectures.MooreJointResult

namespace MooreGap.Fifth
open Filter Real Finset EvenWalk
open scoped Classical

theorem ten : NoSmall 4 := by
  have grows : Tendsto (fun d : ℕ => d-1) atTop atTop := by
    refine tendsto_atTop.2 (fun n => ?_)
    filter_upwards [eventually_ge_atTop (n+1)] with d hd
    omega
  have grow : Tendsto (fun d : ℕ => ((d-1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp grows
  filter_upwards [eventually_ge_atTop 9,
    (tendsto_log_atTop.comp grow).eventually (eventually_ge_atTop 256),
    grow.eventually (Kernel.error_small (by norm_num : (0:ℝ) < 1/100) (by norm_num : (0:ℝ) ≤ 2)),
    grows.eventually (Nonlinear.filtered (by norm_num : (0:ℝ) < 1/1000))]
    with d hd large err bound
  have one : 1 ≤ d := by omega
  have hz : 8 ≤ (d:ℝ)-1 := by linarith [show (9:ℝ) ≤ d by exact_mod_cast hd]
  simp only [Function.comp_apply,Nat.cast_sub one,Nat.cast_one] at large err
  intro V ft dec ne G adj c σ hs h _size _allow near
  have nn : 0 ≤ Joint.gap V d 4 := by unfold Joint.gap; positivity
  have cap : Joint.gap V d 4 ≤ log ((d:ℝ)-1)^(1/8:ℝ)/8 := by
    unfold Joint.gap
    unfold logBound at near
    linarith
  have sm : 8*Joint.gap V d 4 ≤ (d:ℝ)-1 := calc
    _ ≤ log ((d:ℝ)-1)^(1/8:ℝ) := by linarith
    _ ≤ log ((d:ℝ)-1)^((1:ℝ)) :=
      rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ ≤ _ := by rw [rpow_one]; linarith [log_le_sub_one_of_pos (by linarith : 0 < (d:ℝ)-1)]
  have lt : Joint.gap V d 4 < T d 4 := by
    have term := term_le d (show 1 ≤ 4 by decide)
    rw [pow_one] at term
    have base := Nat.cast_le (α:=ℝ) |>.mpr term
    rw [Nat.cast_sub one,Nat.cast_one] at base
    linarith
  obtain ⟨U⟩ := Joint.graph one hs h lt
  refine contradiction one hs h U hz sm large cap ?_ err
  obtain ⟨p,hp,sp,rts⟩ := poly h U
  have eq : ((d-1:ℕ):ℝ) = (d:ℝ)-1 := by rw [Nat.cast_sub one,Nat.cast_one]
  have tr := bound (Joint.gap V d 4) nn (by rw [eq]; exact cap)
    (other U) (y U) hp sp rts (fun i hi => by rw [eq]; exact close hs U hi)
  rw [eq] at tr
  exact tr.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ _)) (by norm_num)) (by linarith))

end MooreGap.Fifth
