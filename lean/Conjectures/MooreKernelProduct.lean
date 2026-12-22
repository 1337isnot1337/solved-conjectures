import Conjectures.MooreKernelBasic

/-! Removing the zero factors exposes the first nonzero coefficient of
a monic polynomial split into real linear factors. -/

namespace MooreGap.Kernel
open Finset Polynomial
noncomputable section

variable {V : Type} [Fintype V]

theorem coefficient (x : V → ℝ) :
    ∃ m : ℕ, (∏ i, (X - C (x i))).coeff m = ∏ i ∈ univ.filter (fun i => x i ≠ 0), -x i := by
  let T := univ.filter fun i => ¬ (x i ≠ 0)
  have eq : ∏ i ∈ T, (X - C (x i)) = X^T.card := by
    rw [← prod_const]
    refine prod_congr rfl fun i hi => ?_
    have zero : x i = 0 := not_not.mp (mem_filter.mp hi).2
    rw [zero,map_zero,sub_zero]
  refine ⟨0+T.card,?_⟩
  rw [← prod_filter_mul_prod_filter_not univ (fun i => x i ≠ 0),eq,coeff_mul_X_pow,
    coeff_zero_prod]
  simp

theorem nonzero_product (x : V → ℝ) {q : ℤ[X]}
    (lift : q.map (Int.castRingHom ℝ) = ∏ i, (X - C (x i))) :
    1 ≤ ∏ i ∈ univ.filter (fun i => x i ≠ 0), |x i| := by
  obtain ⟨m,eq⟩ := coefficient x
  rw [← lift,coeff_map] at eq
  change (q.coeff m:ℝ) = _ at eq
  have ne : q.coeff m ≠ 0 := by
    intro h
    have nz : (∏ i ∈ univ.filter (fun i => x i ≠ 0), -x i) ≠ 0 :=
      prod_ne_zero_iff.mpr fun i hi => neg_ne_zero.mpr (mem_filter.mp hi).2
    exact nz (eq.symm.trans (by rw [h,Int.cast_zero]))
  have hm : (1 : ℝ) ≤ |(q.coeff m:ℝ)| := by
    rw [← Int.cast_abs,← Int.cast_one,Int.cast_le]
    exact Int.one_le_abs ne
  simpa only [eq,abs_prod,abs_neg] using hm

variable [DecidableEq V] {C : Matrix V V ℝ}

theorem map_charpoly (integ : ∀ i j, ∃ n : ℤ, C i j = (n:ℝ)) :
    ∃ q : ℤ[X], q.map (Int.castRingHom ℝ) = C.charpoly := by
  choose a ha using integ
  let A : Matrix V V ℤ := Matrix.of a
  have eq : A.map (Int.castRingHom ℝ) = C := by
    ext i j
    exact (ha i j).symm
  exact ⟨A.charpoly,by rw [← Matrix.charpoly_map,eq]⟩

theorem eigen_product (hC : C.IsHermitian) (integ : ∀ i j, ∃ n : ℤ, C i j = (n:ℝ)) :
    1 ≤ ∏ i ∈ univ.filter (fun i => hC.eigenvalues i ≠ 0), |hC.eigenvalues i| := by
  obtain ⟨q,eq⟩ := map_charpoly integ
  exact nonzero_product _ (eq.trans hC.charpoly_eq)

end
end MooreGap.Kernel
