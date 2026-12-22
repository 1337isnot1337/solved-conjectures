import Conjectures.PostageLinear
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Postage
open Finset
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {W : I → J → ℤ} {U : J → I → ℤ} {d p : ℕ}

variable [DecidableEq J]

def square (e : J ≃ I) (W : I → J → ℤ) : Matrix J J ℤ := Matrix.of fun i j => W (e i) j

omit [Fintype I] in
theorem det_test (e : J ≃ I) (h : Function.Injective (ran W)) :
    (square e W).det ≠ 0 := by
  let f : ℤ →+* ℝ := Int.castRingHom ℝ
  have hin : Function.Injective (f.mapMatrix (square e W)).mulVec := by
    intro x y he
    apply h
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun he j
  have hn := Matrix.mulVec_injective_iff_isUnit.mp hin
  rw [Matrix.isUnit_iff_isUnit_det,← f.map_det] at hn
  exact fun he => hn.ne_zero (by rw [he,map_zero])

theorem square_apply (M N : Matrix J J ℤ) (c : ℤ) (h : M * N = c • (1:Matrix J J ℤ))
    (x : J → ℝ) : ran M (ran N x) = (c:ℝ) • x := by
  have he : ran M (ran N x) = ran (M*N) x := by
    ext i
    simp only [ran,Matrix.mul_apply,Int.cast_sum,Int.cast_mul,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  rw [he,h]
  ext j
  simp [ran,Matrix.one_apply,ite_mul]

theorem square_regular {M : Matrix J J ℤ} (h : M.det ≠ 0) : Regular M := by
  let N := M.det • M.adjugate
  have hr : M*N = (M.det*M.det) • (1:Matrix J J ℤ) := by
    rw [show N = M.det • M.adjugate from rfl,mul_smul_comm,Matrix.mul_adjugate,smul_smul]
  have hl : N*M = (M.det*M.det) • (1:Matrix J J ℤ) := by
    rw [show N = M.det • M.adjugate from rfl,smul_mul_assoc,Matrix.adjugate_mul,smul_smul]
  have hp : 0 < M.det*M.det := mul_self_pos.mpr h
  refine ⟨N,(M.det*M.det).toNat,by omega,?_,?_⟩
  · intro x
    rw [square_apply N M _ hl]
    exact congrArg (fun c : ℝ => c • x) (by exact_mod_cast (Int.toNat_of_nonneg hp.le).symm)
  · intro x
    rw [square_apply M N _ hr]
    exact congrArg (fun c : ℝ => c • x) (by exact_mod_cast (Int.toNat_of_nonneg hp.le).symm)

theorem unsquare (e : J ≃ I) (h : (square e W).det ≠ 0) : Regular W := by
  obtain ⟨U,d,hU⟩ := square_regular h
  let V : J → I → ℤ := fun j i => U j (e.symm i)
  have hv (y : I → ℝ) : ran V y = ran U (y ∘ e) := by
    funext j
    rw [ran,← e.sum_comp]
    simp [V,ran]
  refine ⟨V,d,hU.pos,?_,?_⟩
  · intro x
    rw [hv]
    exact hU.left x
  · intro y
    rw [hv]
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun (hU.right (y ∘ e)) j

end
end Postage
