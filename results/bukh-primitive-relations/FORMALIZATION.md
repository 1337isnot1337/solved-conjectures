# Lean formalization of quadratic growth from a primitive linear relation

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3749) with Claude Opus 5.6.

The Lean development proves the theorem of the [written proof](PROOF.md), the dichotomy on the [landing page](README.md) and the sharp example given there. It has no unproved hypotheses. In particular the linear bound from Bukh's Theorem 3 is proved, not assumed.

[Lean source](../../lean/Conjectures/BukhPrimitiveRelations.lean), with the proofs in the files [Attain](../../lean/Conjectures/BukhPrimitiveRelations/Attain.lean), [Cubics](../../lean/Conjectures/BukhPrimitiveRelations/Cubics.lean), [Seed](../../lean/Conjectures/BukhPrimitiveRelations/Seed.lean), [Tables](../../lean/Conjectures/BukhPrimitiveRelations/Tables.lean), [Lower](../../lean/Conjectures/BukhPrimitiveRelations/Lower.lean), [Upper](../../lean/Conjectures/BukhPrimitiveRelations/Upper.lean), [Main](../../lean/Conjectures/BukhPrimitiveRelations/Main.lean) and [Example](../../lean/Conjectures/BukhPrimitiveRelations/Example.lean). All names below are in the namespace `BukhPrimitiveRelations`.

## Definitions

**Lean excerpt**

```lean
def IsLMatrix (L : Finset F) {n : ℕ} (M : Matrix (Fin n) (Fin n) F) : Prop :=
  (∀ i, M i i = 0) ∧ ∀ i j, i ≠ j → M i j ∈ L

def HasPrimitiveRelation (L : Finset F) : Prop :=
  ∃ A : F → ℤ, ∑ x ∈ L, A x = 1 ∧ ∑ x ∈ L, (A x : F) * x = 0

noncomputable def N (r : ℕ) (L : Finset F) : ℕ∞ :=
  ⨆ (n : ℕ) (_ : ∃ M : Matrix (Fin n) (Fin n) F, IsLMatrix L M ∧ M.rank ≤ r), (n : ℕ∞)
```

Here `F` is an arbitrary field, and matrices need not be symmetric in the definition of `N`. The coefficients sum to one in the integers. The quantity `N r L` is a supremum in the extended natural numbers, so no finiteness is assumed. The theorem `N_le_pow` shows that it is at most $`(r+1)^{\lvert L\rvert}`$ when zero is not in `L`, and `exists_eq_N` shows that it is then a maximum. If zero is in `L`, it is infinite (`N_eq_top`).

## Main theorems

**Lean excerpt**

```lean
theorem exists_symmetric_matrix {L : Finset F} (hL : HasPrimitiveRelation L) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∃ M : Matrix (Fin n) (Fin n) F,
      M.IsSymm ∧ IsLMatrix L M ∧ (M.rank : ℝ) ≤ C * √n

theorem quadratic_growth {L : Finset F} (hL : HasPrimitiveRelation L) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, ∃ n : ℕ, c * (r : ℝ) ^ 2 ≤ n ∧ (n : ℕ∞) ≤ N r L

theorem linear_or_quadratic {L : Finset F} (hne : L.Nonempty) :
    (∀ r : ℕ, N r L ≤ (L.card * (r + 1) : ℕ)) ∨
      ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, ∃ n : ℕ, c * (r : ℝ) ^ 2 ≤ n ∧ (n : ℕ∞) ≤ N r L
```

* `exists_symmetric_matrix` is the main theorem. The constant depends on `L` (and the field containing it) but not on the order `n`. The written statement assumes that the elements of `L` are nonzero. The Lean theorem does not need this.
* `quadratic_growth` is the lower bound asked for by Bukh, for every `r`.
* `linear_or_quadratic` is the dichotomy. For the empty set the bound with the factor `L.card` fails, because the zero matrix of order one is allowed, so `L` is assumed nonempty.
* `linear_of_no_relation` is the linear half of Bukh's Theorem 3, and `hasPrimitiveRelation_iff` says that a nonempty `L` has a primitive linear relation exactly when no bound $`C(r+1)`$ holds for all `r`. `hasPrimitiveRelation_iff_exists` is the equivalence as Bukh states it, with $`r+1`$ in place of $`r`$.

## The example

`exL` is the set $`\{x,y,z,2(x+y+z)/7\}`$ in the fraction field of the polynomial ring in three variables over the rationals. The theorem `mem_exL` lists its elements.

* `example_relation_iff` shows that the integer coefficients of a primitive linear relation on this set are exactly $`-2,-2,-2,7`$.
* `example_quadratic` gives both bounds, with the upper bound $`N(r,L)\le(r+1)^2`$ for every `r`. The specialization step is `rank_specialize`.

## How the proof is represented

`FacRank M k` says that a matrix is a product through an inner dimension `k`. All coordinate matrices are factored over the integers, so one factorization bounds the rank over every field. `Attainable a` is the attainability of Section 2 of the written proof, with the bound $`C(\lfloor\sqrt n\rfloor+1)`$ in place of $`C\sqrt n`$.

* `attainable_seed` is Section 3, `Attainable.product` is Section 4, `attainable_three` is Section 5 and `attainable_units` is Section 6.
* The ten pencils of cubics are given by two linear equations each over the field with five elements. Their incidences with the six rational points, and the fact that two of them meet only at zero, are checked by determinants and explicit linear combinations. Projective transformations do not appear.
* The parameters of the five added spaces are chosen in a field of $`5^j`$ elements with $`j\ge3`$. Each pencil excludes the roots of one nonzero polynomial of degree at most two.
* The finite tables, including the row and column sums of the eight-by-eight table, are evaluated by `decide` in the Lean kernel.

For the linear bound a prime divides the coefficient sum of every integer relation on `L`. The row combinations of the matrix then form a quotient of a lattice of rank at most $`\lvert L\rvert r`$, and reducing modulo the prime sends the matrix to $`J-I`$.

The bounds from other papers quoted in the [account of earlier work](PRIOR-ART.md) are not formalized. All proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
