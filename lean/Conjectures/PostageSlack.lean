import Conjectures.PostageBoard

namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

open Filter
open scoped Topology

variable {Q C t R : ℕ}

theorem slack (C d Q : ℕ) :
    ∀ᶠ t : ℕ in atTop, (Q+1)*(t+C)^d ≤ (Q+2)*t^d := by
  have hu := (tendsto_const_nhds (x:=(Q:ℝ)+1)).mul ((small C).pow d)
  rw [one_pow,mul_one] at hu
  filter_upwards [hu.eventually (gt_mem_nhds (show (Q:ℝ)+1 < Q+2 by linarith)),
    eventually_gt_atTop 0] with t ht hp
  have htp : 0 < (t:ℝ) := by exact_mod_cast hp
  have he : (t:ℝ)+C = (1+(C:ℝ)/t)*t := by rw [add_mul,one_mul,div_mul_cancel₀ _ htp.ne']
  have hh : ((Q:ℝ)+1)*((t:ℝ)+C)^d ≤ ((Q:ℝ)+2)*(t:ℝ)^d := by
    rw [he,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht.le (pow_nonneg htp.le _)
  exact_mod_cast hh

theorem gap (hh : 2 ≤ h) (t : ℕ) : t^h + t ≤ (t+1)^h := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hh
  rw [show n+2 = n+1+1 by rfl,pow_succ,pow_succ (t+1),mul_add,mul_one]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _))
    ((Nat.le_succ t).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _))

theorem inflate (hh : 0 < h) (t C : ℕ) : t^h + C ≤ (t+C)^h := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hh
  rw [pow_succ,pow_succ (t+C),mul_add]
  apply Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) _))
  by_cases hc : C = 0
  · simp [hc]
  exact Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)

theorem cap (hu : 0 < u) :
    (s*(u+1))^h ≤ 2^h*((s*u)^h+1) := by
  have hh : s*(u+1) ≤ 2*(s*u) := by
    rw [mul_add,mul_one,two_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hu) _
  refine (Nat.pow_le_pow_left hh _).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.le_succ _)

end
end Postage.Lift
