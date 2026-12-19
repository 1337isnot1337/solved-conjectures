# Lean formalization of the lower half of the clique-partition ratio

The target is the [theorem in PROOF.md](PROOF.md): $`\lim_{n\to\infty}R_n=1/56`$ with $`R_{7t}\ge 1/56+11/(392t)`$. The module [`ErdosFaudreeOrdmanCliqueRatio`](../../lean/Conjectures/ErdosFaudreeOrdmanCliqueRatio.lean) proves the **lower half** completely: the four-periphery construction, the finite lower bound $`R_{7t}\ge 1/56+11/(392t)`$ at orders $7t$ (an inequality; equality or optimality at each order is not claimed), the strict endpoint for infinitely many orders and the lower limit $`\liminf R_n\ge 1/56`$. The upper half, $`\limsup R_n\le 1/56`$, is **not** formalized. Only its two elementary reduction steps are checked.

## Definitions

For a finite vertex type, `IsEdgeCliqueCover G F` says that every member of the finset family `F` is a clique of `G` and every edge of `G` lies in some member. `IsEdgeCliquePartition G F` says that every member is a clique and every edge lies in exactly one member. `cc G` and `cp G` are the least cardinalities of such families, defined by `sInf`; existence is proved from the partition into single edges. `R n` is the supremum, a maximum over a finite set, of $`\mathrm{cp}(H)/(n^2\,\mathrm{cc}(H))`$ over all `H : SimpleGraph (Fin n)` with nonempty edge set. All graphs are Mathlib's `SimpleGraph`.

The construction `G t r` lives on `Fin (7 * t + r)`. A labeling transported from the model type of $3t$ central vertices, four peripheries of $t$ vertices and $r$ isolated vertices defines adjacency: distinct labeled vertices are adjacent unless they lie in two different peripheries.

## Main statement

**Lean excerpt**

```lean
theorem lower_half :
    (∀ t : ℕ, 1 ≤ t → 1 / 56 + 11 / (392 * (t : ℝ)) ≤ R (7 * t)) ∧
    {n : ℕ | ∃ H : SimpleGraph (Fin n), H.edgeSet.Nonempty ∧
      (n : ℝ) ^ 2 / 56 < (cp H : ℝ) / cc H}.Infinite ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, 1 / 56 - ε ≤ R n)
```

In words: $`R_{7t}\ge 1/56+11/(392t)`$ for every $t\ge1$; the strict inequality $`\mathrm{cp}(H)/\mathrm{cc}(H)\gt n^2/56`$ holds for infinitely many orders $n$; and for every $\varepsilon\gt0$ eventually $`R_n\ge 1/56-\varepsilon`$, using padding by up to six isolated vertices.

The supporting construction theorems are `cc_G_eq_four` ($`\mathrm{cc}=4`$ for $t\ge1$, including the lower bound that a clique meets at most one periphery) and `cp_G_ge` ($`2\,\mathrm{cp}\ge 7t^2+11t`$).

**Lean excerpt**

```lean
theorem cc_G_eq_four (t r : ℕ) (ht : 1 ≤ t) : cc (G t r) = 4
theorem cp_G_ge (t r : ℕ) : 7 * t ^ 2 + 11 * t ≤ 2 * cp (G t r)
```

The proof of `cp_G_ge` follows the written weight argument. Cross edges have weight $1$, central edges $-1$ and peripheral edges $-2$. `S_clique_le` proves that every clique has ordered weight at most $2$, which is the integer inequality

```math
ab-\binom a2-2\binom b2\le 1 .
```

`sum_S_partition` proves by double counting that the clique weights over any edge partition add up to the total weight $`7t^2+11t`$ over ordered pairs. All counting is symbolic in $t$ and $r$; the finite label tables ($6\times 6$ labels) are checked by kernel `decide`. No `native_decide` is used.

## Upper-bound steps that are covered

**Lean excerpt**

```lean
theorem cp_div_le_inv_two_cc {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.edgeSet.Nonempty) :
    (cp G : ℝ) / ((n : ℝ) ^ 2 * cc G) ≤ 1 / (2 * cc G)
theorem cp_eq_one_of_cc_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h : cc G = 1) : cp G = 1
```

These are the steps in PROOF.md showing that an unbounded cover number, or cover number one, gives a vanishing normalized ratio.

## Not covered

The upper bound $`\limsup R_n\le 1/56`$ is not formalized. The missing parts are the passage to limiting type proportions, the fixed-cutoff profile program with its rounding via Pippenger–Spencer, the limiting dual, the table of bounds on $F$ for minimum cover sizes $2$ to $8$ and their finite certificates (simplex, star, square, five- and six-label interval checks, packing and slope tables), and the overlap estimate for at least nine covers. Consequently the module does not prove $`\lim R_n=1/56`$ or that $1/56$ is the largest constant in the strict formulation; it proves only that the construction exceeds $1/56$ strictly at every order $7t$ (so $1/56$ is approached from above along these orders) and that $`\liminf R_n\ge 1/56`$.

## Axioms

The axiom check for `lower_half`, `cc_G_eq_four`, `cp_G_ge`, `cp_div_le_inv_two_cc` and `cp_eq_one_of_cc_eq_one` reports only `propext`, `Classical.choice` and `Quot.sound`. The module builds with `lake build Conjectures.ErdosFaudreeOrdmanCliqueRatio` under the default lakefile.
