import Conjectures.MooreSpectrumRoots
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-! The common spectral input to the girth and diameter arguments.
Only one copy of the degree is removed. -/

namespace MooreGap.Spectrum
open Finset Polynomial
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d k : ℕ} {r : ℝ}

theorem graph (reg : G.IsRegularOfDegree d)
    (hrow : ∀ u, ∑ v, |(Walk.P ((d:ℝ)-1) (G.adjMatrix ℝ) k +
      Walk.P ((d:ℝ)-1) (G.adjMatrix ℝ) (k-1)) u v - 1| = r) :
    ∃ p : ℤ[X], p.Monic ∧ (p.map (Int.castRingHom ℝ)).Splits ∧
      (let R := (p.map (Int.castRingHom ℝ)).roots
       R.card + 1 = Fintype.card V ∧ (∀ a ∈ R, |Roots.F ((d:ℝ)-1) k a| ≤ r) ∧
       ∀ j, (R.map (Roots.P ((d:ℝ)-1) j)).sum + Roots.P ((d:ℝ)-1) j d =
         Matrix.trace (Walk.P ((d:ℝ)-1) (G.adjMatrix ℝ) j)) := by
  have h : (G.adjMatrix ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  have rows (u : V) : (∑ v, G.adjMatrix ℝ u v) = (d:ℝ) := by
    simpa only [Matrix.mulVec_apply_eq_sum,Function.const_apply,mul_one] using
      SimpleGraph.adjMatrix_mulVec_const_apply_of_regular (v := u) (a := (1:ℝ)) reg
  have lift : (G.adjMatrix ℤ).charpoly.map (Int.castRingHom ℝ) = (G.adjMatrix ℝ).charpoly := by
    rw [← Matrix.charpoly_map]
    congr 1
    ext u v
    simp
  obtain ⟨i,hi⟩ := anchor h
  have principal := mass_eigen h rows i hi
  obtain ⟨p,hp,sp,roots⟩ := remove_principal h (G.adjMatrix ℤ).charpoly_monic lift i principal
  refine ⟨p,hp,sp,?_⟩
  dsimp only
  rw [roots]
  refine ⟨?_,?_,?_⟩
  · rw [Multiset.card_map,← Finset.card_def,card_erase_add_one (mem_univ _),card_univ]
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp ha
    exact other_bound h rows hi (mem_erase.mp hj).1 hrow
  · intro j
    exact (congrArg (fun a => _ + Roots.P ((d:ℝ)-1) j a) principal.symm).trans
      (trace_others h i _ j)

end
end MooreGap.Spectrum
