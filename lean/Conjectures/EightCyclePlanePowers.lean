import Conjectures.EightCycleRatio

/-! Round both the field order and the fiber size up to powers of
three. The box inequality uses the fourth power of the field order. -/

namespace EightCycle.Plane
open Finset Filter
open scoped Classical
noncomputable section

open Real

def gap (α : ℝ) := max 0 (4*α-1)

def scale (C : ℝ) := 8*C+1

def factor (C : ℝ) := 4*(3*scale C)^4+1

theorem gap_lt {α : ℝ} (ha : 0 < α) (ht : α < 1/3) : gap α < α :=
  max_lt ha (by linarith)

theorem round {s : ℝ} (hs : 1 ≤ s) :
    ∃ k : ℕ, 0 < k ∧ s ≤ (3:ℝ)^k ∧ (3:ℝ)^k ≤ 3*s := by
  obtain ⟨k,lo,hi⟩ := exists_nat_pow_near hs (show (1:ℝ) < 3 by norm_num)
  exact ⟨k+1,by omega,hi.le,by rw [pow_succ']; exact mul_le_mul_of_nonneg_left lo (by norm_num)⟩

theorem scale_ge {C : ℝ} (hc : 0 < C) : 1 ≤ scale C := by unfold scale; linarith

theorem factor_ge (C : ℝ) : 1 ≤ factor C := by unfold factor; exact le_add_of_nonneg_left (by positivity)

theorem volume {C α n : ℝ} {k j : ℕ} (hn : 1 ≤ n)
    (upper : (3:ℝ)^k ≤ 3*(scale C*n^α)) (lower : factor C*n^gap α ≤ (3:ℝ)^j) :
    4*((3:ℝ)^k)^4 ≤ n*3^j := by
  have pn : 0 < n := by linarith
  have h : α*(↑(4:ℕ):ℝ) ≤ 1+gap α := by
    have a : 4*α-1 ≤ gap α := le_max_right _ _
    push_cast
    linarith
  calc
    _ ≤ 4*(3*(scale C*n^α))^4 := by gcongr
    _ = 4*(3*scale C)^4 * n^(α*(↑(4:ℕ):ℝ)) := by rw [rpow_mul_natCast pn.le]; ring
    _ ≤ factor C * n^(1+gap α) := by
      apply mul_le_mul (show 4*(3*scale C)^4 ≤ factor C from le_add_of_nonneg_right zero_le_one)
        (rpow_le_rpow_of_exponent_le hn h) (by positivity) (zero_le_one.trans (factor_ge _))
    _ = n*(factor C*n^gap α) := by rw [rpow_add pn,rpow_one]; ring
    _ ≤ n*3^j := mul_le_mul_of_nonneg_left lower pn.le

end
end EightCycle.Plane
