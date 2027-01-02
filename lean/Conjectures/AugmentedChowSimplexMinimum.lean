import Conjectures.AugmentedChowSimplexMinimum.CorollaryB
import Conjectures.AugmentedChowSimplexMinimum.ABIndex

/-!
# The simplex minimises the augmented Chow γ-coefficients of polytopes

Formalization of `results/augmented-chow-simplex-minimum`. Faustini, Ferroni and Piazza conjectured that among the
polytopes of a fixed dimension the simplex minimises the γ-coefficients of the right and of the left augmented Chow
polynomial.

The theorems depend on one published theorem that is not proved here, Karu's relative hard Lefschetz theorem for
subdivisions of fans. It is the explicit hypothesis `KaruRHL`. The other cited theorems are proved: the
formulas of Ehrenborg and Readdy, the results of Billera and Ehrenborg on vertex stars, and Ehrenborg's lifting
theorem. Karu's theorem that the toric `g`-numbers of polytopes are nonnegative is derived from `KaruRHL`.

Main results:

* `theoremA`, `theoremA_simplex`, `theoremA_polar`: Theorem A, the comparison with the simplex in every dimension, and
  the polar form.
* `exists_vertexFigure_pyramid`, in this file: the polytopes in Theorem A exist in every positive dimension.
* `corollaryB_left`, `corollaryB_right`, `gamma_nonneg`: Corollary B and the nonnegativity of the γ-coefficients.
* `left_ge_pyramid`, `right_ge_pyramid`: the comparison with pyramids over vertex figures and facets.
* `cdIndex_simplex_le`: the simplex minimises the `cd`-index.
* `simplex_table`: the γ-coefficients of the simplices of dimension 2 to 5, without hypotheses.
* `ehrenborg_lifting`, `ehrenborg_lifting_shelling`: Ehrenborg's lifting theorem, without hypotheses.
* `abIndex_eq_cdx`: the `cd`-index that is used here is the usual one.

Files: `Words`, `Identities` (Sections 1, 2 and 5 of the proof), `Poset`, `PosetMaps`, `Chow` (Eulerian posets, the
`cd`-index, toric `g`-polynomials, Chow functions), `Vertex`, `Star`, `Local`, `Compare` (Sections 3, 4 and 6 for posets),
`Euler`, `Config`, `Polytope`, `Support`, `Pyramid`, `Polar` (polytopes and their face lattices), `Fan`, `LocalVertex`
(Karu's theorem and the cone at a vertex), `Pairing`, `Shelling`, `SemiStep`, `Section`, `Ext`, `Subfacet`, `Lifting`
(line shellings and the lifting theorem), `TheoremA`, `Gamma`, `CorollaryB`, `ABIndex`.
-/

namespace AugmentedChowSimplexMinimum

/-- At every vertex of a polytope of positive dimension there are a vertex figure `Q` and a pyramid `R` over it, and
`R` has the dimension of `P`. So the hypotheses of `theoremA` and `left_ge_pyramid` can always be satisfied. -/
theorem exists_vertexFigure_pyramid {N : ℕ} (P : Polytope N) (hP : 1 ≤ P.dim) {V : Face P} (hV : IsAtom V) :
    ∃ (M : ℕ) (Q R : Polytope M), Nonempty (Face Q ≃o Set.Icc V (⊤ : Face P)) ∧ IsPyramid R Q ∧ R.dim = P.dim := by
  have hV1 : frank P V = 1 := by rw [(isEulerian_face P).cov _ _ (bot_covBy_iff.2 hV), frank_bot]
  have hVt : V < ⊤ := lt_of_le_of_ne le_top (by rintro rfl; rw [frank_top] at hV1; omega)
  obtain ⟨_, Q, ⟨e⟩⟩ := exists_vertexFigure P hVt
  obtain ⟨M, Q', R, ⟨e'⟩, hR⟩ := exists_pyramid Q
  have h1 := (cdx_vertex P hV1 Q' (e'.trans e)).2
  have h2 := hR.cdIndex.2
  exact ⟨M, Q', R, ⟨e'.trans e⟩, hR, by omega⟩

end AugmentedChowSimplexMinimum
