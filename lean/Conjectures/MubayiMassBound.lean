import Conjectures.MubayiSimplex
import Conjectures.MubayiMassPeak

/-! Separate the contribution of each block from the constant
part of the apex cone, then bound their total correction. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

open Finset

def partValue (z p q t : ℝ) := t^3*p + z*t^2*q - (z/2)*t^2

theorem part_le {z p q t s : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t) (hs : t ≤ s)
    (h : (p ≤ g ∧ q ≤ 1/4) ∨ (p ≤ 1/27 ∧ q ≤ 1/3)) :
    partValue z p q t ≤ slope z s * t^2 := by
  unfold slope partValue
  have gp : 0 ≤ g := by norm_num [g]
  rcases h with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg t))
    linarith only [mul_le_mul_of_nonneg_left hp (pow_nonneg ht 3),
      mul_le_mul_of_nonneg_left hq (mul_nonneg hz (sq_nonneg t)),
      mul_le_mul_of_nonneg_right hs (mul_nonneg gp (sq_nonneg t))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg t))
  linarith only [mul_le_mul_of_nonneg_left hp (pow_nonneg ht 3),
    mul_le_mul_of_nonneg_left hq (mul_nonneg hz (sq_nonneg t)),
    mul_le_mul_of_nonneg_right hs (sq_nonneg t)]

variable {I : Type} [Fintype I] {B : I → Block} {z : ℝ} {x : I → ℝ}
  {w : ∀ i, (B i).V → ℝ} {D : ℕ}

theorem objective_parts (B : I → Block) (z : ℝ) (x : I → ℝ) (w : ∀ i, (B i).V → ℝ) :
    Objective B z x w = z*(∑ i, x i)^2/2 +
      ∑ i, partValue z (Pol (B i).edges (w i)) (Pol (B i).link (w i)) (x i) := by
  unfold Objective partValue
  rw [sum_sub_distrib, ← mul_sum]
  ring

theorem mass_bound (h : Valid B z x w) (big : 100000 ≤ D)
    (test : 2/27*(1-1/(D:ℝ)) ≤ Objective B z x w)
    (upper : ∀ i, let p := Pol (B i).edges (w i)
                  let q := Pol (B i).link (w i)
                  (p ≤ g ∧ q ≤ 1/4) ∨ (p ≤ 1/27 ∧ q ≤ 1/3)) :
    3/10 ≤ z ∧ z ≤ 2/5 ∧ ∀ i, x i ≤ 1/20 := by
  let s := ∑ i, x i
  have hs : 0 ≤ s := sum_nonneg fun i _ => h.masses i
  have small (i : I) : x i ≤ s := single_le_sum (fun j _ => h.masses j) (mem_univ _)
  have sqs : ∑ i, (x i)^2 ≤ s^2 := by
    calc
      _ ≤ ∑ i, s*x i := sum_le_sum fun i _ => by
        rw [sq]; exact mul_le_mul_of_nonneg_right (small i) (h.masses i)
      _ = _ := by rw [← mul_sum, sq]
  have le : Objective B z x w ≤ z*s^2/2 + slope z s*(∑ i, (x i)^2) := by
    rw [objective_parts, mul_sum]
    exact add_le_add le_rfl (sum_le_sum fun i _ =>
      part_le h.apex (h.masses i) (small i) (upper i))
  have hd : (100000:ℝ) ≤ D := by exact_mod_cast big
  have one := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 100000) hd
  have lower : 2/27-1/100000 ≤ Objective B z x w := by linarith only [test,one]
  obtain ⟨a,b,limit⟩ := mass_peak hs h.total (sum_nonneg fun i _ => sq_nonneg (x i)) sqs
    (lower.trans le)
  refine ⟨a,b,fun i => ?_⟩
  have bound := (single_le_sum (f:=fun j => (x j)^2)
    (fun j _ => sq_nonneg (x j)) (mem_univ i)).trans limit
  nlinarith only [bound,sq_nonneg (x i - 1/20)]

end
end LiuMubayiNonjump.Canopy
