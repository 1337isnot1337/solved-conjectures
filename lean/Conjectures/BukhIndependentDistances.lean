import Conjectures.BukhIndependentDistances.Main

/-!
# Bukh's algebraically independent distance question (negative answer)

Formalization of the self-contained three-dimensional finite construction of
`results/bukh-independent-distances/finite.md`.

* `BukhIndependentDistances.exists_finite_not_colorable`: for every `q` there are `k` positive
  distances, algebraically independent over `ℚ`, and a finite point set of `ℝ³` whose distance
  graph has no proper `q`-colouring.
* `BukhIndependentDistances.bukh_question_false_finite` and
  `BukhIndependentDistances.bukh_question_false`: no bound on the (finite-subgraph or whole-space)
  chromatic number in `ℝ³` depends only on the dimension.
* `BukhIndependentDistances.bukh_question_false_dim`: the same in every dimension `n ≥ 3`.

Submodules: `Fourier` (finite Fourier/Hoffman test), `Scale` (scale lemma and cancellation),
`Pairing` (the pairing bound `Q ≥ -f - g`), `Averages` (summing the costs over scales),
`Signs` (sign vectors and the lattice obstruction), `Indep` (algebraically independent reals in
prescribed intervals), `Field` (number field lattices), `Construct` (parameters), `Geometry`
(the map to `ℝ³`) and `Main` (the final theorems).
-/

