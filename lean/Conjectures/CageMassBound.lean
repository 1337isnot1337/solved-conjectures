import Conjectures.CageMassSlope
import Conjectures.CageMassCore

namespace MooreGap.Cage.Mass
open Finset Roots Real Filter Topology
noncomputable section

variable {m : ℕ} {a x B D : ℝ}

theorem kernel_diff (ba : ∀ j, |p j a| ≤ B) (bx : ∀ j, |p j x| ≤ B) (m : ℕ) :
    |K m a x - K m a a| ≤ m * (B * (|x-a| * (m * B^2))) := by
  have hb : 0 ≤ B := (abs_nonneg _).trans (ba 0)
  rw [K,K,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range m, B * (|x-a| * (m * B^2)) := by
      refine sum_le_sum fun j hj => ?_
      rw [← mul_sub,delta,abs_mul,abs_mul]
      have le : (j:ℝ) ≤ m := by exact_mod_cast (mem_range.mp hj).le
      refine mul_le_mul (ba j) ?_ (by positivity) hb
      exact mul_le_mul_of_nonneg_left
        ((slope_abs bx ba _).trans (mul_le_mul_of_nonneg_right le (sq_nonneg B)))
        (abs_nonneg _)
    _ = _ := by simp

theorem pointwise (hd : 2 < D) (hm : 257 ∣ m+1) (i : Fin 256)
    (ba : ∀ j, |p j (alpha i)| ≤ B) (bx : ∀ j, |p j x| ≤ B)
    (hx : |(D+x)/(D+alpha i)| ≤ 2) :
    |test D m i x - ((m:ℝ)+1)| ≤
      (2*w i * m * (B * (m * B^2)) + ((m:ℝ)+1)/(D+alpha i)) * |x-alpha i| := by
  have wp := w_pos i
  have dp := denom hd i
  let r := (D+x)/(D+alpha i)
  have eq : test D m i x - ((m:ℝ)+1) =
      r * w i * (K m (alpha i) x - K m (alpha i) (alpha i)) +
      (r-1) * ((m:ℝ)+1) := by
    rw [test,← at_center hm i]
    unfold r
    ring
  rw [eq]
  refine (abs_add_le _ _).trans ?_
  have er : r-1 = (x-alpha i)/(D+alpha i) := by
    unfold r
    field_simp
    ring
  rw [abs_mul,abs_mul,abs_of_pos wp,abs_mul,er,abs_div (x-alpha i),abs_of_pos dp,
    abs_of_pos (by positivity : (0:ℝ) < m+1)]
  apply le_trans (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_right hx wp.le) (kernel_diff ba bx m)
      (abs_nonneg _) (by positivity)) (le_refl _))
  apply le_of_eq
  ring

theorem far (hd : 2 < D) (hm : 257 ∣ m+1) (i : Fin 256)
    {δ E : ℝ} (hδ : 0 < δ) (out : δ ≤ |x-alpha i|)
    (he : |(D+x)*p m x| ≤ E) :
    |test D m i x| ≤ w i / (D+alpha i) * (E/δ) := by
  have dp := denom hd i
  have wp := w_pos i
  have eq : test D m i x * (x-alpha i) =
      w i / (D+alpha i) * (p (m-1) (alpha i)*((D+x)*p m x)) := by
    calc
      _ = w i / (D+alpha i) * ((D+x) * ((x-alpha i)*K m (alpha i) x)) := by
        unfold test
        ring
      _ = _ := by rw [cross hm]; ring
  have b := congrArg (fun t : ℝ => |t|) eq
  rw [abs_mul,abs_mul,abs_of_pos (div_pos wp dp),abs_mul,prev_abs hm,one_mul] at b
  rw [← mul_div_assoc,le_div_iff₀ hδ]
  exact (mul_le_mul_of_nonneg_left out (abs_nonneg _)).trans
    (b.le.trans (mul_le_mul_of_nonneg_left he (div_pos wp dp).le))

end
end MooreGap.Cage.Mass
