import Conjectures.MooreKernelProduct
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! An integer characteristic polynomial remains integral after taking products
over specializations at every root, including multiplicities. -/

namespace MooreGap.Cage.Delta
open Polynomial Finset
noncomputable section

variable {V : Type} [Fintype V]

def Lift (x : V → ℝ) : Prop :=
  ∃ p : ℤ[X], p.map (Int.castRingHom ℝ) = ∏ i, (X - C (x i))

abbrev extend : ℤ[X] →+* ℝ[X] := mapRingHom (Int.castRingHom ℝ)

theorem lift_eval {x : V → ℝ} (hx : Lift x) (g : ℤ[X][X]) :
    ∃ q : ℤ[X], q.map (Int.castRingHom ℝ) =
      ∏ i, eval (C (x i)) (g.map extend) := by
  obtain ⟨p,hp⟩ := hx
  have eq : (p.map C).map extend = ∏ i, (X - C (C (x i))) := by
    have a : extend.comp C = C.comp (Int.castRingHom ℝ) := Subsingleton.elim _ _
    rw [Polynomial.map_map,a,← Polynomial.map_map,hp,Polynomial.map_prod]
    simp
  let n := (g.map extend).natDegree
  let m := ((p.map C).map extend).natDegree
  refine ⟨resultant (p.map C) g m n, ?_⟩
  change extend _ = _
  rw [← resultant_map_map]
  unfold m
  rw [eq, resultant_prod_left _ _ _ _ (by simp) (le_refl _)]
  exact prod_congr rfl fun i _ => by
    rw [natDegree_X_sub_C,resultant_X_sub_C_left _ _ _ (le_refl _)]

end
end MooreGap.Cage.Delta
