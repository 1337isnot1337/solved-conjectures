import Conjectures.CageOddBasic

/-! An alternating sign test at the unperturbed nodes and the left endpoint. -/

namespace MooreGap.Cage.Odd
open Roots
noncomputable section

theorem p_edge (s : ℕ) : p s (-2) = (-1)^s * ((s:ℝ)+1) := by
  induction s using Nat.twoStepInduction with
  | zero => norm_num [p_zero]
  | one => norm_num [p_one]
  | more n ih jh =>
    rw [p_step,ih,jh,pow_succ _ (n+1),pow_succ]
    push_cast
    ring

private theorem continuous_p (s : ℕ) : Continuous (p s) := by
  induction s using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact continuous_id
  | more n ih jh =>
    rw [show p (n+2) = fun x => x * p (n+1) x - p n x from funext (p_step n)]
    exact (continuous_id.mul jh).sub ih

theorem continuous_F (b : ℝ) (s : ℕ) : Continuous (F b s) :=
  (continuous_p s).add (continuous_const.mul (continuous_p (s-1)))

variable {s : ℕ} {b : ℝ}

theorem alpha_left (i : Fin s) : -2 < alpha i := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (theta_pos i).le le_rfl (theta_lt i)
  rw [Real.cos_pi] at h
  rw [alpha]
  linarith

theorem signed_value (i : Fin s) (b : ℝ) : (-1)^i.val * F b s (alpha i) = b := by
  rw [F,root,zero_add,prev,pow_succ]
  have sq : ((-1:ℝ)^i.val)^2 = 1 := by
    rw [← pow_mul,mul_comm _ 2,pow_mul]
    norm_num
  linear_combination b * sq

theorem edge_sign (h1 : b ≤ 1) (n : ℕ) :
    (-1)^n * F b (n+1) (-2) < 0 := by
  rw [F,Nat.add_sub_cancel,p_edge,p_edge,pow_succ]
  push_cast
  have sq : ((-1:ℝ)^n)^2 = 1 := by
    rw [← pow_mul,mul_comm _ 2,pow_mul]
    norm_num
  have eq : (-1:ℝ)^n * ((-1)^n * -1 * ((n:ℝ)+1+1) + b * ((-1)^n * ((n:ℝ)+1))) =
      b * ((n:ℝ)+1) - ((n:ℝ)+1+1) := by
    linear_combination (b * ((n:ℝ)+1) - ((n:ℝ)+1+1)) * sq
  rw [eq]
  linarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ (n:ℝ)+1 by positivity)]

theorem left_point (hb : 0 < b) (h1 : b ≤ 1) (i : Fin s) :
    ∃ y : ℝ, -2 ≤ y ∧ y < alpha i ∧ (-1)^i.val * F b s y < 0 ∧
      ∀ j : Fin s, i < j → alpha j ≤ y := by
  by_cases step : i.val+1 < s
  · let k : Fin s := ⟨i.val+1,step⟩
    refine ⟨alpha k,(alpha_left k).le,alpha_anti s (show i < k from Nat.lt_succ_self _),?_,?_⟩
    · have e := signed_value k b
      change (-1:ℝ)^(i.val+1) * F b s (alpha k) = b at e
      rw [pow_succ] at e
      linarith
    · exact fun j hij => (alpha_anti s).antitone (show k ≤ j from hij)
  · refine ⟨-2,le_rfl,alpha_left i,?_,?_⟩
    · have e := edge_sign h1 i.val
      rw [show i.val+1 = s by omega] at e
      exact e
    · intro j hij
      omega

theorem between (hb : 0 < b) (h1 : b ≤ 1) (i : Fin s) :
    ∃ x : ℝ, -2 < x ∧ x < alpha i ∧ (∀ j : Fin s, i < j → alpha j < x) ∧ F b s x = 0 := by
  obtain ⟨y,hy,lt,neg,below⟩ := left_point hb h1 i
  have pos : 0 < (-1)^i.val * F b s (alpha i) := by rw [signed_value]; exact hb
  have c : Continuous (fun x => (-1)^i.val * F b s x) := continuous_const.mul (continuous_F b s)
  obtain ⟨x,hx,h⟩ := intermediate_value_Ioo lt.le c.continuousOn
    (show (0:ℝ) ∈ Set.Ioo ((-1)^i.val * F b s y) ((-1)^i.val * F b s (alpha i)) from ⟨neg,pos⟩)
  exact ⟨x,hy.trans_lt hx.1,hx.2,fun j hij => (below j hij).trans_lt hx.1,
    (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (by norm_num))⟩

end
end MooreGap.Cage.Odd
