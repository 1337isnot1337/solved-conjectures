# Lean formalization

The Lean development proves the case $`\mu=1`$ of the finiteness question, for every $`\lambda`$. This includes the case $`\mu=1`$, $`\lambda\gt0`$ of [the written proof](PROOF.md). It also proves two ranges of parameters with $`\mu\ge2`$. The remaining parameters with $`\mu\ge2`$ are not covered.

All names below are in the namespace `WeetmanLocalFinite`. The final theorems are in [WeetmanLocalFinite.lean](../../lean/Conjectures/WeetmanLocalFinite.lean).

## Definition

Let $`G`$ be a simple graph on any vertex type. `IsLocallySRG G v k l m` says that for every vertex $`x`$ the graph induced on the neighbors of $`x`$ is connected, is not complete, is finite, and is strongly regular with parameters $`(v,k,\lambda,\mu)`$, written `v k l m`. The parameters are the same at every vertex. The graphs at different vertices need not be isomorphic. Strong regularity is Mathlib's `SimpleGraph.IsSRGWith`.

**Lean excerpt**

```lean
def IsLocallySRG (G : SimpleGraph V) (v k l m : ℕ) : Prop :=
  ∀ x, (G.induce (G.neighborSet x)).Connected ∧ G.induce (G.neighborSet x) ≠ ⊤ ∧
    ∃ (_ : Fintype (G.neighborSet x)) (_ : DecidableRel (G.induce (G.neighborSet x)).Adj),
      (G.induce (G.neighborSet x)).IsSRGWith v k l m
```

The theorem `isLocallySRG_iff` shows that the definition does not depend on the choice of the `Fintype` and decidability instances.

## Theorems

**Lean excerpt**

```lean
theorem finite_of_mu_eq_one {G : SimpleGraph V} {v k l : ℕ} (hc : G.Connected)
    (h : IsLocallySRG G v k l 1) : Finite V

theorem finite_of_mu_ge_two_of_lambda_small {G : SimpleGraph V} {v k l m : ℕ} (hc : G.Connected)
    (h : IsLocallySRG G v k l m) (hm : 2 ≤ m) (hl : l ≤ m ∨ l ^ 2 ≤ k) : Finite V

theorem finite_of_mu_ge_two_of_eigenvalues {G : SimpleGraph V} {v k l m : ℕ} (hc : G.Connected)
    (h : IsLocallySRG G v k l m) {p q : ℝ} (hp : 0 ≤ p) (hpq : p * q = k - m)
    (hsub : p - q = l - m) (hq : 2 < q) (hqm : q ^ 2 ≤ m * (q - 2)) : Finite V
```

- `finite_of_mu_eq_one`: a connected graph with this local structure and $`\mu=1`$ has finitely many vertices. There is no condition on $`\lambda`$ and no unproved hypothesis.
- `finite_of_mu_ge_two_of_lambda_small`: the same conclusion for $`\mu\ge2`$ when $`\lambda\le\mu`$ or $`\lambda^2\le k`$.
- `finite_of_mu_ge_two_of_eigenvalues`: the same conclusion when the neighborhood graphs have nonprincipal eigenvalues $`p\ge0`$ and $`-q`$ with $`q\gt2`$ and $`q^2\le\mu(q-2)`$. The hypotheses give $`p`$ and $`q`$ by the equations $`pq=k-\mu`$ and $`p-q=\lambda-\mu`$. The last condition forces $`\mu\ge q+2`$.

## The case of one common neighbor

The proof follows the plan of the written proof, with $`q=\lambda+1`$. Its parts are:

- [Link.lean](../../lean/Conjectures/WeetmanLocalFinite/Link.lean): the bound $`k\ge q(q+1)`$, the bound on the adjacency form, and the expansion lemma for the neighborhood graphs;
- [Growth.lean](../../lean/Conjectures/WeetmanLocalFinite/Growth.lean): the matching along shortest paths, the growth recurrence, and the resulting bound on the distance layers;
- [Operator.lean](../../lean/Conjectures/WeetmanLocalFinite/Operator.lean): the norm bound for the adjacency operator of an infinite graph on square-summable functions;
- [Radial.lean](../../lean/Conjectures/WeetmanLocalFinite/Radial.lean): the test function $`s^{-d(o,x)}`$, where $`d(o,x)`$ is the distance from a fixed vertex $`o`$, and the final contradiction;
- [Numeric.lean](../../lean/Conjectures/WeetmanLocalFinite/Numeric.lean): the numerical inequality.

The formal proof differs from the written one in these points:

- The case $`q=2`$ is not excluded separately, because the numerical inequality holds there too.
- The case $`q=1`$ follows from the growth recurrence alone.
- Two elementary statements about symmetric operators on a real Hilbert space replace the spectral theorem.
- In the line count, a star on each line replaces a tree.
- The numerical inequality is proved by positivity of polynomials instead of monotonicity.
- The proof does not use that the neighborhood graphs are connected.

## The two ranges with more common neighbors

[Diameter.lean](../../lean/Conjectures/WeetmanLocalFinite/Diameter.lean) proves that a connected regular graph is finite if its Bakry–Émery curvature has a positive lower bound. The files [Curvature.lean](../../lean/Conjectures/WeetmanLocalFinite/Curvature.lean), [CurvatureNumeric.lean](../../lean/Conjectures/WeetmanLocalFinite/CurvatureNumeric.lean) and [MuGeTwo.lean](../../lean/Conjectures/WeetmanLocalFinite/MuGeTwo.lean) prove such a bound in the two ranges. The curvature computation follows Section 6.1 of [Chen's paper](https://arxiv.org/abs/2610.36620v2), which proves finiteness for all $`\mu\gt1`$.

## What is not covered

- The case $`\mu\ge2`$ is open in Lean when $`\lambda\gt\mu`$, $`\lambda^2\gt k`$, and the eigenvalue condition above fails. The published theorem for these parameters is Theorem 1.15 of Chen's paper. No Lean theorem here assumes it.
- Chen's explicit diameter bound is not formalized.
- The development does not decide whether a strongly regular graph with $`\mu=1`$ and $`\lambda\gt0`$ exists.
