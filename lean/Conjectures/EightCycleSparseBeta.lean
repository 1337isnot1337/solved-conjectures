import Conjectures.EightCycleSparseOrder
import Conjectures.EightCycleDenseOrder

/-! Conversion from the sparse edge-count estimates to the exact
rounded power in the exponent question. -/

namespace EightCycle
open Finset Filter
open scoped Classical
noncomputable section

open Real

private theorem exponent_comparison {β n m : ℝ} (hn : 1 ≤ n)
    (lo : n*n^(1-β) ≤ m) (hi : m ≤ 2*n*n^(1-β)) :
    n^(max 0 (3-4*β)) ≤ 1+(m/n)^4/n ∧
      1+(m/n)^4/n ≤ 17*n^(max 0 (3-4*β)) := by
  have pn : 0 < n := by linarith
  have dl : n^(1-β) ≤ m/n := (le_div_iff₀' pn).mpr lo
  have du : m/n ≤ 2*n^(1-β) := (div_le_iff₀ pn).mpr (by linarith only [hi])
  have eq : n^(3-4*β) = (n^(1-β))^4/n := by
    rw [show 3-4*β = (1-β)*(4:ℕ)-1 by push_cast; ring,rpow_sub pn,rpow_one,
      rpow_mul_natCast pn.le]
  have e₁ : n^(3-4*β) ≤ (m/n)^4/n := by
    rw [eq]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) dl _) pn.le
  have e₂ : (m/n)^4/n ≤ 16*n^(3-4*β) := by
    rw [eq,← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ pn.le
    exact (pow_le_pow_left₀ (le_trans (by positivity) dl) du 4).trans_eq (by ring)
  constructor
  · rcases le_total 0 (3-4*β) with h|h
    · rw [max_eq_right h]
      linarith only [e₁]
    rw [max_eq_left h,rpow_zero]
    exact le_add_of_nonneg_right (by positivity)
  · linarith only [e₂,one_le_rpow hn (le_max_left 0 (3-4*β)),
      rpow_le_rpow_of_exponent_le hn (le_max_right 0 (3-4*β))]

theorem sparse_beta_of_boundary (ex : Boundary.Examples)
    {β : ℝ} (hb : 2/3 ≤ β) (ht : β < 1) : SharpOrder β (max 0 (3-4*β)) := by
  obtain ⟨a,b,pa,pb,bounds⟩ :=
    sparse_of_boundary ex (c:=1) (C:=2) (by norm_num) (by norm_num)
      (sub_pos.mpr ht) (by linarith)
  refine ⟨a,17*b,pa,by positivity,?_⟩
  filter_upwards [bounds,eventually_ge_atTop 1] with n spec hn
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨lo,hi⟩ := edge_range ht one
  obtain ⟨low,h,graph,high⟩ := spec _ (by rw [one_mul]; exact lo) hi
  obtain ⟨hl,hu⟩ := exponent_comparison one lo hi
  refine ⟨?_,h,graph,high.trans ((mul_le_mul_of_nonneg_left hu pb.le).trans_eq (by ring))⟩
  intro X _ G size edges
  obtain ⟨H,hH,ord,num⟩ := low X G size edges
  exact ⟨H,hH,ord,(mul_le_mul_of_nonneg_left hl pa.le).trans num⟩

end
end EightCycle
