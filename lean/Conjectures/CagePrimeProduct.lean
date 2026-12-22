import Conjectures.CagePrimeMatrix

/-! The nonzero walk eigenvalues have absolute product at least one
because the walk matrix has integer entries. -/

namespace MooreGap.Cage.Prime
open Finset Matrix Spectrum

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ}

theorem raw_product (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d)
    (h : (G.adjMatrix ℝ).IsHermitian) (j : ℕ) :
    let f := fun v => Roots.P ((d:ℝ)-1) j (h.eigenvalues v)
    1 ≤ ∏ v ∈ univ.filter (fun v => f v ≠ 0), |f v| := by
  let W := Walk.P ((d:ℝ)-1) (G.adjMatrix ℝ) j
  have integ (u v : V) : ∃ n : ℤ, W u v = (n:ℝ) := by
    refine ⟨(EvenWalk.row G j u v).card,?_⟩
    simp only [W,EvenWalk.row_poly hd reg,Int.cast_natCast]
  have ev (i : V) := mul_walk (eigen h i) ((d:ℝ)-1) j
  obtain ⟨U,he,_,u⟩ := Joint.conjugate h ev
  obtain ⟨q,eq⟩ := Kernel.map_charpoly integ
  refine Kernel.nonzero_product _ (q := q) ?_
  rw [eq]
  unfold W
  rw [he,charpoly_mul_comm,← Matrix.mul_assoc,u,Matrix.one_mul,charpoly_diagonal]

end MooreGap.Cage.Prime
