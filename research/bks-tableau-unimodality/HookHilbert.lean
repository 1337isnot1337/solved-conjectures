import HookComponent
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Hilbert functions

Measure the codimension of the ideal in each weight space. For a
regular form of degree d, adjoining it takes a difference with lag d.
-/

namespace HookAudit.Forms
open MvPolynomial Module

noncomputable section
variable {ι : Type} [Finite ι] {w : ι → ℕ} {d : ℕ} {f : Poly ι} {I : Ideal (Poly ι)}

def hilbert (w : ι → ℕ) (I : Ideal (Poly ι)) : Seq :=
  fun n => (finrank ℚ (space w n) : ℤ) - finrank ℚ (piece w I n)

theorem space_finite (hw : ∀ i, w i ≠ 0) (n : ℕ) : FiniteDimensional ℚ (space w n) :=
  Module.Finite.iff_fg.mpr (weightedHomogeneousSubmodule_fg ℚ w hw n)

omit [Finite ι] in
theorem piece_le (w : ι → ℕ) (I : Ideal (Poly ι)) (n : ℕ) : piece w I n ≤ space w n :=
  inf_le_left

theorem nonnegative (hw : ∀ i, w i ≠ 0) (I : Ideal (Poly ι)) (n : ℕ) :
    0 ≤ hilbert w I n := by
  have := space_finite hw n
  exact sub_nonneg.mpr (Int.ofNat_le.mpr (Submodule.finrank_mono (piece_le w I n)))

theorem hilbert_step (hw : ∀ i, w i ≠ 0) (g : Graded w I)
    (hf : f ∈ space w d) (reg : RegularMod I f) :
    hilbert w (adjoin I f) = diff d (hilbert w I) := by
  by_cases zero : f = 0
  · have top : I = ⊤ := top_unique fun y _ => reg y (by simp [zero])
    have triv (n : ℕ) : hilbert w ⊤ n = 0 := by
      have eq : piece w ⊤ n = space w n := inf_eq_left.mpr (fun _ _ => Submodule.mem_top)
      rw [hilbert,eq,sub_self]
    have e : adjoin ⊤ f = ⊤ := top_unique le_sup_left
    rw [top,e]
    funext n
    simp only [diff,triv,ite_self,sub_zero]
  funext n
  by_cases le : d ≤ n
  · have := space_finite hw n
    have := space_finite hw (n-d)
    have := Submodule.finiteDimensional_of_le (piece_le w I n)
    let u := LinearMap.mulLeft ℚ f
    have inj : Function.Injective u := fun _ _ h => mul_left_cancel₀ zero h
    have size (V : Submodule ℚ (Poly ι)) : finrank ℚ (V.map u) = finrank ℚ V :=
      (Submodule.equivMapOfInjective u inj V).finrank_eq.symm
    have h := Submodule.finrank_sup_add_finrank_inf_eq
      (piece w I n) ((space w (n-d)).map u)
    rw [← piece_ge g hf le,piece_inf reg hf le,size,size] at h
    rw [diff,ite_eq_left le]
    have arith (a b c d e : ℕ) (eq : b+e = c+d) :
        (a:ℤ)-b = ((a:ℤ)-c)-((d:ℤ)-e) := by omega
    exact arith _ _ _ _ _ h
  rw [diff,ite_eq_right le,sub_zero]
  unfold hilbert
  rw [piece_lt g hf (by omega)]

theorem series (hw : ∀ i, w i ≠ 0) {ds fs} (s : System w ds fs) :
    Graded w (Ideal.ofList fs) ∧
      hilbert w (Ideal.ofList fs) = factors ds (hilbert w ⊥) := by
  induction s with
  | nil =>
    rw [Ideal.ofList_nil]
    refine ⟨?_,rfl⟩
    intro y hy n
    rw [Ideal.mem_bot] at hy
    simp [hy]
  | @snoc ds fs d f _ hom reg ih =>
    have eq : Ideal.ofList (fs ++ [f]) = adjoin (Ideal.ofList fs) f := by
      rw [Ideal.ofList_append,Ideal.ofList_singleton]
      rfl
    rw [eq]
    refine ⟨graded_adjoin ih.1 hom,?_⟩
    rw [hilbert_step hw ih.1 hom reg,ih.2,factors_append]
    rfl

end
end HookAudit.Forms
