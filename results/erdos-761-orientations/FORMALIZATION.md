# Lean formalization of the orientation bounds

This is a partial formalization of the [result page](README.md). The module proves the main bound of the first result there, for every fixed dichromatic number, together with its consequence that $`\delta(G)\to\infty`$ when $`n\to\infty`$ and $`s\ge\epsilon\ln n`$. It also proves the second result, the bound for set-defined graphs, with the cover theorems behind it. It does not prove the quantitative estimate or the disjoint-cycle bound mentioned under the first result, or any of the third result. The theorems are partial results on [Erdős problem 761](https://www.erdosproblems.com/761). The ordinary Erdős–Neumann-Lara conjecture remains open, and nothing here settles it.

[Lean source](../../lean/Conjectures/Erdos761Orientations.lean)

All declarations are in the namespace `Erdos761Orientations`. The proofs use no external theorem beyond Mathlib. Every probabilistic step is a finite count. The main theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

* Graphs are Mathlib `SimpleGraph`s and $`s`$ is Mathlib's `SimpleGraph.chromaticNumber`.
* `Orientation G` chooses exactly one direction on every edge.
* `Orientation.AvoidsMonoC4 f` says that no four distinct vertices of one colour of `f` form a directed four-cycle. A partition into $`q`$ sets is a map to `Fin q`.
* `Orientation.IsDicolouring f` says that no colour class contains a directed cycle. `Orientation.dichromaticNumber` is the least number of colours of such a map, and `maxDichromaticNumber G` is its largest value over all orientations, written $`\delta(G)`$ in the notes.
* `IsLocalBicliqueCover` and `IsFractionalBicliqueCover` are finite families of complete bipartite subgraphs with the edge coverage and vertex load conditions of the notes. The sides need not be independent in the graph.
* `IsFractionalPieceCover` is a finite weighted family of bipartite graphs mapped into the graph by homomorphisms. A piece counts once at each vertex of its image, and no piece has an induced matching of $`r+1`$ edges in its domain.
* `tsize s` is $`t=\lceil 8\log_2(2s)\rceil`$, `L s b` is $`L(s,b)=\lceil e(b+1)((b+1)\ln(2s)+1)\rceil`$, and `matchingBound r t` is $`4rt\sum_{i\le r}\binom{4rt}{i}`$.

## Set-defined graphs

`set_defined_orientation_bound` fixes the dimension $`d`$ first and then gives a constant $`c_d\gt 0`$. The constant works for every Boolean test, every value set, every finite family of distinct $`d`$-tuples and every $`s\ge2`$. Some orientation needs at least $`c_d s/(\ln(2s))^3`$ colours to avoid monochromatic directed four-cycles.

**Lean excerpt**

```lean
theorem set_defined_orientation_bound (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (φ : (Fin d → Fin d → Prop) → Prop) {A V : Type*} [Fintype V]
      (x : V → Fin d → A), Function.Injective x →
      ∀ G : SimpleGraph V, (∀ u v, u ≠ v → (G.Adj u v ↔ φ fun i j => x u i = x v j)) →
      ∀ s : ℕ, G.chromaticNumber = s → 2 ≤ s →
        ∃ O : Orientation G, ∀ (q : ℕ) (f : V → Fin q), O.AvoidsMonoC4 f →
          c * s / Real.log (2 * s) ^ 3 ≤ q
```

The test `φ` is an arbitrary function of the $`d^2`$ truth values of $`x_i=y_j`$, so it covers every Boolean combination. `set_defined_maxDichromaticNumber_bound` states the same lower bound for $`\delta(G)`$.

## Cover theorems

* `local_biclique_cover_bound` gives the lower bound $`s/L(s,d(t-1))`$ of the [integral cover note](biclique-covers.md). `local_biclique_cover_bound_asymptotic` gives the form $`cs/(d^2(\ln(2s))^3)`$ with an absolute constant.
* `fractional_biclique_cover_bound` is Theorem 1 of the [fractional cover note](recursive/covers.md), with the bound $`s/L(s,\lceil 2D(t-1)\rceil)`$. `fractional_biclique_cover_bound_asymptotic` gives $`cs/(D^2(\ln(2s))^3)`$ with an absolute constant.
* `bounded_induced_matching_cover_bound` is Theorem 2 of that note, with the bound $`s/L(s,\lceil 4DB\rceil)`$. `bounded_induced_matching_cover_bound_asymptotic` gives $`cs/(\ln(2s))^{2r+3}`$ for fixed $`D`$ and $`r`$. `bipartite_subgraph_cover_bound` and `low_rank_cover_bound` are the cases of bipartite subgraphs and of nonzero patterns of matrices of rank at most $`r`$ over any field.
* `exists_uniform_orientation` shows that one orientation, chosen before any cover, satisfies both theorems for all covers.

The supporting lemmas are `exists_tournament`, `exists_separating` and `matching_le_bound`. The tournament count uses row and column sums of nested matrices in place of linear orders. The density step uses Mathlib's Turán bound, and the trace count uses Mathlib's Sauer–Shelah lemma.

## Fixed dichromatic number

`fixed_palette_order_bound` is the main bound of the [order-bound note](fixed-palette-order-bound.md). Here `Real.log^[q]` is the $`q`$-fold natural logarithm $`L_q`$.

**Lean excerpt**

```lean
theorem fixed_palette_order_bound (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      N ≤ Fintype.card V → maxDichromaticNumber G ≤ q →
      ∀ s : ℕ, G.chromaticNumber = s →
        0 < Real.log^[q] (Fintype.card V) ∧
        (s : ℝ) ≤ C * Real.log (Fintype.card V) / Real.log^[q] (Fintype.card V)
```

* `deletion_estimate` is the estimate on deletions that proves it: at most $`n\exp(-c_qKL_{q-1}(K))+B_qu_q`$ deleted vertices leave a $`K`$-colourable graph.
* `fixed_palette_exponential_bound` is the form $`n\ge\exp(c_q(s-1)L_{q-1}(s-1))`$ for large $`s`$.
* `maxDichromaticNumber_unbounded_of_log_chromatic` says that for fixed $`\epsilon\gt 0`$ and $`q`$, every sufficiently large graph with $`s\ge\epsilon\ln n`$ has $`\delta(G)\gt q`$.

The Lean proof differs from the note in a few constants. It starts the peeling at degree sixteen, and it bounds acyclic orientations by a vertexwise inequality in place of the arithmetic-geometric mean step.

## Not covered

* The third result of the result page, the [limitation construction](recursive/README.md) on common induced acyclic sets.
* The growing-palette bound $`\delta(G)\ge\log^*n-O_\epsilon(1+\log^*(\log^*n))`$ and its explicit thresholds $`T_q(r)`$.
* The lower bound on the number of vertex-disjoint cycles in a possible counterexample, which uses the Erdős–Pósa theorem.
* The remarks on graphs of girth at least five and on the limits of the cover method.
