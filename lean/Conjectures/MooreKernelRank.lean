import Conjectures.MooreKernelScale

/-! Rank from the common row sum of a symmetric nonnegative integral matrix. -/

namespace MooreGap.Kernel
open Finset Matrix Filter Real
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {C : Matrix V V ℝ} {a : ℝ}

theorem rank_lower (hC : C.IsHermitian) (integ : ∀ i j, ∃ n : ℤ, C i j = (n:ℝ))
    (nn : ∀ i j, 0 ≤ C i j) (rows : ∀ i, ∑ j, C i j = a) (ha : 0 < a) :
    (Fintype.card V:ℝ) ≤ (C.rank:ℝ)*a := by
  have symm (i j : V) : C j i = C i j :=
    congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp hC) i) j
  have lo (i j : V) : C i j ≤ C i j * C j i := by
    obtain ⟨n,hn⟩ := integ i j
    rw [symm i j,← sq,hn]
    exact_mod_cast Int.le_self_sq n
  have bound (i : V) : ∑ j, |C i j| ≤ a := by
    simp only [abs_of_nonneg (nn i _),rows,le_refl]
  have tr : Matrix.trace (C*C) = ∑ i, hC.eigenvalues i ^ 2 := by
    simpa only [H,weight,one_pow,inv_one,one_smul,pow_one,sub_sub_cancel,div_one]
      using trace_H hC 1 1
  apply le_of_mul_le_mul_right _ ha
  let S := univ.filter fun i => hC.eigenvalues i ≠ 0
  calc
    _ = ∑ _i : V, a := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ Matrix.trace (C*C) := by
      refine sum_le_sum fun i _ => ?_
      rw [Matrix.diag_apply,Matrix.mul_apply,← rows i]
      exact sum_le_sum fun j _ => lo i j
    _ = ∑ i ∈ S, hC.eigenvalues i ^ 2 := by
      rw [tr]
      exact (sum_subset (subset_univ S) (fun i hi ni => by
        have z : hC.eigenvalues i = 0 := by simpa only [S,mem_filter,hi,true_and,not_not] using ni
        rw [z,zero_pow (by decide : 2 ≠ 0)])).symm
    _ ≤ ∑ _i ∈ S, a^2 := sum_le_sum fun i _ =>
      sq_le_sq.mpr ((eigen_bound hC bound i).trans (le_abs_self _))
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,hC.rank_eq_card_non_zero_eigs,Fintype.card_subtype,
        mul_assoc,sq]

theorem at_least_one [Nonempty V] (hC : C.IsHermitian)
    (integ : ∀ i j, ∃ n : ℤ, C i j = (n:ℝ)) (nn : ∀ i j, 0 ≤ C i j)
    (rows : ∀ i, ∑ j, C i j = a) (ha : 0 < a) : 1 ≤ a := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Fintype.card_pos (α := V)) :
    0 < (Fintype.card V:ℝ))
  rw [mul_one]
  exact (rank_lower hC integ nn rows ha).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr C.rank_le_card_width) ha.le)

theorem principal_small :
    ∀ᶠ z : ℝ in atTop, 100 * z^2 * (log z)^(1/8:ℝ) ≤ z^3/100 := by
  have h := isLittleO_log_rpow_rpow_atTop (1/8:ℝ) zero_lt_one
  filter_upwards [eventually_ge_atTop 0,h.def (by norm_num : (0:ℝ) < 1/10000)]
    with z hz hlim
  simp only [rpow_one,Real.norm_eq_abs,abs_of_nonneg hz] at hlim
  linarith only [mul_le_mul_of_nonneg_left ((le_abs_self _).trans hlim) (sq_nonneg z)]

end
end MooreGap.Kernel
