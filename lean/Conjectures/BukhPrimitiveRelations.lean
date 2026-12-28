import Conjectures.BukhPrimitiveRelations.Example

/-!
# Quadratic growth from a primitive linear relation

Let `L` be a finite subset of a field `F`. An `L`-matrix is a square matrix with zero diagonal and
all off-diagonal entries in `L`, and `N r L` is the supremum of the orders of `L`-matrices of rank at
most `r`. A primitive linear relation is a family of integers `A x`, for `x ∈ L`, with sum one in `ℤ`
and `∑ A x • x = 0` in `F`.

* `exists_symmetric_matrix`: a primitive linear relation gives symmetric `L`-matrices of every order
  `n` and rank at most `C √n`, with `C` depending only on `L`.
* `quadratic_growth`: then `N r L ≥ c r²` for all `r`, with `c > 0` depending only on `L`. This is
  the lower bound asked for by Bukh.
* `linear_or_quadratic`, `hasPrimitiveRelation_iff`: the dichotomy, with a proof of the linear bound
  of Bukh's Theorem 3 when there is no primitive linear relation.
* `example_relation_iff`, `example_quadratic`: the four-element set for which the exponent two is
  sharp.

The files are `Attain` (matrices of labels and the product rule), `Cubics` and `Seed` (the
construction from binary cubics in characteristic five), `Tables` (the two weighted tables), `Lower`,
`Upper`, `Main` and `Example`.
-/
