import Conjectures.CagePrimeScale
import Conjectures.CagePrimeRoots

/-! Normalized adjacency spectrum for a graph near the even Moore bound.
All eigenvalues occur with their full multiplicities in the moments
and integer product. The residual estimate omits one principal index. -/

namespace MooreGap.Cage.Prime
open Finset Spectrum
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d m : ℕ}

theorem spectrum (hd : 3 ≤ d) (hg : Graph.Data G d m) :
    let z := (d:ℝ)-1
    let t := Real.sqrt z
    let D := (d:ℝ)/t
    ∃ (x : V → ℝ) (a : V), x a = D ∧ (∀ v, |x v| ≤ D) ∧
    (∀ v, v ≠ a → |(D+x v)*Roots.p m (x v)| ≤ d*Graph.slack d m/t^(m+1)) ∧
    (∀ j ≤ m, ∑ v, Roots.p j (x v) = (Fintype.card V:ℝ) *
      (if Even j then (t⁻¹)^j else 0)) ∧
    (∀ i j : Fin 256,
      (univ.filter (fun v => x v = Roots.alpha i)).card +
      (univ.filter (fun v => x v = -Roots.alpha i)).card =
      (univ.filter (fun v => x v = Roots.alpha j)).card +
      (univ.filter (fun v => x v = -Roots.alpha j)).card) ∧
    1 ≤ ∏ v ∈ univ.filter (fun v => Roots.p 256 (x v) ≠ 0), |z^128 * Roots.p 256 (x v)| := by
  have h : (G.adjMatrix ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  let t := Real.sqrt ((d:ℝ)-1)
  have hz : 0 < (d:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < d by omega))
  have ht : 0 < t := Real.sqrt_pos.mpr hz
  have sq : t^2 = (d:ℝ)-1 := Real.sq_sqrt hz.le
  obtain ⟨a,ha⟩ := anchor h
  refine ⟨fun v => h.eigenvalues v/t,a,?_,?_,?_,scaled_moment hg h ht sq,
    paired h hd ht rfl,scaled_product (by omega) hg.regular h ht sq⟩
  · exact congrArg (fun x => x/t) (mass_eigen h (rows hg) a ha)
  · intro v
    rw [abs_div,abs_of_pos ht]
    exact div_le_div_of_nonneg_right (eig_bound hg h v) ht.le
  · exact fun v hv => scaled_residual ht sq (other hg h ha hv)

end
end MooreGap.Cage.Prime
