import Conjectures.CageMassBasic

/-! On each closed interval inside the path spectrum all path
polynomials are uniformly bounded. Their divided differences grow
at most linearly with the degree. -/

namespace MooreGap.Cage.Mass
open Finset Roots Real Filter Topology
noncomputable section

theorem formula (a x : ℝ) (m : ℕ) :
    slope m a x = ∑ j ∈ range m, p (m-1-j) a * p j x := by
  induction m using Nat.twoStepInduction with
  | zero => simp [slope]
  | one => simp [slope,p_zero]
  | more n ih jh =>
    rw [slope_step,jh,ih,sum_range_succ _ (n+1)]
    simp only [show n+2-1 = n+1 by omega,Nat.add_sub_cancel,Nat.sub_self,p_zero,one_mul]
    rw [sum_range_succ _ n,sum_range_succ _ n]
    simp only [show n+1-n = 1 by omega,Nat.sub_self,p_zero,p_one,one_mul,mul_add]
    have e :
        ∑ j ∈ range n, p (n+1-j) a * p j x =
          a * (∑ j ∈ range n, p (n-j) a * p j x) -
            ∑ j ∈ range n, p (n-1-j) a * p j x := by
      rw [mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      rw [show n+1-j = n-1-j+2 by omega,show n-j = n-1-j+1 by omega,p_step]
      ring
    rw [e]
    ring

theorem slope_abs {a x B : ℝ} (ba : ∀ j, |p j a| ≤ B) (bx : ∀ j, |p j x| ≤ B)
    (n : ℕ) : |slope n a x| ≤ n*B^2 := by
  rw [formula]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range n, B^2 := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul,sq]
      exact mul_le_mul (ba (n-1-j)) (bx j) (abs_nonneg _) ((abs_nonneg _).trans (ba 0))
    _ = _ := by simp

theorem interior_bound (i : Fin 256) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ x : ℝ in 𝓝 (alpha i), ∀ j : ℕ, |p j x| ≤ B := by
  have pos := w_pos i
  let B := 1 + 2/√(w i)
  refine ⟨B,le_add_of_nonneg_right (by positivity),?_⟩
  have ct : Continuous (fun x : ℝ => 4-x^2) := by fun_prop
  filter_upwards [ct.continuousAt.eventually (lt_mem_nhds
    (show w i < 4-alpha i^2 by linarith only [w_eq i,pos]))] with x hx
  change w i < 4-x^2 at hx
  intro j
  have b : (4-x^2) * p j x ^ 2 ≤ 4 := by
    nlinarith only [invariant x j,sq_nonneg (2*p (j+1) x - x*p j x)]
  have c : (|p j x| * √(w i))^2 ≤ 2^2 := by
    rw [mul_pow,sq_abs,sq_sqrt pos.le]
    nlinarith only [b,mul_le_mul_of_nonneg_right hx.le (sq_nonneg (p j x))]
  have h : |p j x| ≤ 2/√(w i) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [c]
  exact h.trans (le_add_of_nonneg_left zero_le_one)

end
end MooreGap.Cage.Mass
