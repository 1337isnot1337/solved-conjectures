module

public import Conjectures.PereiraPloskerTrumping.Criterion
public import Conjectures.PereiraPloskerTrumping.Counterexample
public import Conjectures.PereiraPloskerTrumping.Affirmative
public import Conjectures.PereiraPloskerTrumping.Slope
public import Conjectures.PereiraPloskerTrumping.Vectors

/-! # Trumping of infinite probability vectors and the conjecture of Pereira and Plosker

Main results, all in the namespace `PereiraPloskerTrumping`.

* `countable_catalyst_iff`: the exact catalyst criterion for countable probability vectors of
  finite entropy with distinct positive multisets.
* `countable_catalyst_iff_of_slope`: the catalyst criterion when only the boundary slope of the
  difference of power sums is finite.
* `GenDirichlet.hasPositiveMultiplier_iff`: the boundary criterion for a positive multiplier of a
  real generalized Dirichlet series.
* `exists_counterexample`, `conjecture_false_halfPlane`: Conjecture 1 fails when a simple zero is
  read as a nonzero derivative from the closed half-plane, even for a uniformly convergent
  differentiated series.
* `exists_vector_counterexample`, `exists_vector_counterexample_of_modulus`: such counterexamples
  as differences of power sums of two probability vectors, also with a prescribed concave
  modulus of continuity that fails the Dini condition.
* `conjecture_dini`, `conjecture_holomorphic`: Conjecture 1 holds under a Dini condition on the
  boundary derivative, and for a zero of a holomorphic extension through `1`.
-/
