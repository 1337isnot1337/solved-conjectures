# Lean formalization of the port array cost

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3666) with Claude Opus 5.6.

The definitions model [Definition 3.2 of Ramani](https://arxiv.org/pdf/2608.16035v1#page=4) and Section 1 of the [written proof](PROOF.md). `J` is a simple graph on a finite type `V`, and `IsPortArray J N a ψ` says that the columns `ψ i : Fin N → Fin (a i)` separate all pairs of rows along every edge. `portCost J w N` is the least cost $`P_N`$ of such an array, and `productCost J w N` is $`L_N`$. Costs are positive real numbers. Both minima are attained (`portCost_isLeast`, `productCost_isLeast`).

**The formalization is partial.** The assertions about large $`N`$ for arbitrary graphs use a published theorem of [Glock, Joos, Kim, Kühn and Osthus](https://ems.press/content/serial-article-files/32568?nt=1#page=9) (Theorem 3.6, deduced there from work of Keevash). It has not been formalized. For a fixed graph `J` it is stated as the proposition `PartiteDecompositionTheorem J`, in the case where each vertex of `J` has its own class, and it appears as an explicit hypothesis of every theorem that needs it. All names below are in the namespace `RamaniPortCost`.

## Proved without hypotheses

* `portCost_eq_of_bipartite_core` is Theorem 1 for graphs with bipartite 3-core: $`P_N=L_N`$ for every $`N\ge1`$, with an equitable optimal array. The stronger statement of Section 4, that every label vector satisfying the edge products has an equitable array, is `equitablyRealizable_of_bipartite_core`. The bipartite edge coloring with balanced color classes is proved in the submodule `Equitable`.
* `portCost_eq_of_two_degenerate` applies Theorem 1 to 2-degenerate graphs. `portCost_asymptotic_of_bipartite_core` and `maxCrownEdges_asymptotic_of_bipartite_core` are formulas (3) and (8) when the graph, or the port graph, has a bipartite 3-core.
* `productCost_eq` is Theorem 2 for every $`N\ge1`$. The inductive relation `Reduction` describes the runs of the greedy procedure, with any choice among sets of maximum ratio, and `exists_reduction_nonisolates` gives a run for every graph. `productCost_asymptotic` is formula (3) with $`L_N`$ in place of $`P_N`$. `Reduction.leadCoeff_eq` and `leadCoeff_eq_iff` give the loss $`(\sqrt A-\sqrt B)^2`$ for each recorded pair and the condition for the full coefficient.
* `portCost_eq_aux` is the formula of Section 2 for $`P_N`$ through the auxiliary graph, for every $`N`$. `portCost_two` identifies the case $`N=2`$ with the weighted independent set problem on `J`. `card_auxVertex` counts the $`\lvert V\rvert(2^N-N-1)`$ vertices of the auxiliary graph, and `complete_four` proves $`L_4=8`$ and $`P_4=10`$ for $`K_4`$ with unit costs.
* `four_row_criterion` is Theorem 3: under the neighborhood condition, equality at every positive order, equality at four rows and 3-colorability are equivalent. `exists_equitable_optimal` gives the equitable optimal arrays at every order. `condition_of_regular` and `condition_of_degree` are the two cases of the neighborhood condition mentioned in Section 7.
* `star_portCost`, `star_asymptotic` and `cycle_portCost` treat the examples in Section 1.
* `isPortArray_iff` and `crownOrder_isLeast` cover the crown construction of Section 6. The columns form a port array exactly when the copies of each template edge in different rows share at most one vertex, and the least number of vertices for $`N`$ rows is $`bN+P_N`$.
* `pencil_portGraph` and `deleted_portGraph` derive the two port graphs of Section 6 from a finite projective plane. The second only needs nine lines with no three concurrent. `pencil_productCost` and `deleted_productCost` evaluate $`L_N`$ for them at every $`N\ge1`$.
* `pencil_all_orders_iff` shows that the pencil formula for $`P_N`$ holds at every order exactly when $`q+1-h\le3`$. `deleted_four_rows` shows that the order-eight formula fails at $`N=4`$.

## Conditional on the published theorem

The hypothesis is `PartiteDecompositionTheorem J` for the graph in question. As a check of its statement, it is proved for graphs without edges and for a single edge (`partiteDecompositionTheorem_bot`, `partiteDecompositionTheorem_edge`).

* `exists_array_of_decompositionTheorem` is the lemma of Section 5. For fixed `J`, $`c\gt0`$ and $`C`$ there is a threshold beyond which all labels between $`c\sqrt N`$ and $`C\sqrt N`$ on the nonisolated vertices, with edge products at least $`N`$, have an array with prescribed fibers. Here `IsTarget` says that the prescribed fibers in a column are $`\lfloor N/a_i\rfloor`$ or $`\lfloor N/a_i\rfloor+1`$ and sum to $`N`$.
* `portCost_eq_of_decompositionTheorem` is Theorem 1 for an arbitrary graph: there is a threshold, depending on `J` and `w`, beyond which $`P_N=L_N`$ and an optimal array can be chosen equitable.
* `portCost_asymptotic` is formula (3) for $`P_N`$, with one error constant for all $`N\ge1`$.
* `maxCrownEdges_asymptotic` is formula (8). The template must cover its points, have edges with at least two points, and have a nonempty private set. The error constant is uniform in $`n\ge0`$.
* `pencil_portCost` and `deleted_portCost` give $`P_N=1+q(q+1-h)t-q\epsilon_N`$ and $`P_N=36t-8\epsilon_N`$ for all sufficiently large $`N`$.

**Lean excerpt**

```lean
theorem portCost_eq_of_decompositionTheorem (J : SimpleGraph V) {w : V → ℝ} (hw : ∀ i, 0 < w i)
    (hdec : PartiteDecompositionTheorem J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, portCost J w N = productCost J w N ∧
      ∃ a, EquitablyRealizable J N a ∧ cost w a = portCost J w N
```

The conditions under which the published theorem is applied are proved. `exists_host` constructs, for all large orders, a typical partite graph with the exact prescribed degrees, and `partiteDivisible_of_degrees` checks its divisibility. Its proof takes a random graph, applies Hoeffding's inequality, and corrects the degrees on one side of each pair and then on the other. It lets the first correction also fix the number of edges, so it does not condition on the exact edge count as the written proof does.

The crown-freeness of the construction is Ramani's Theorem 3.3 and is not formalized. Neither is the existence of any particular projective plane or of nine suitable lines in one.

[Top module](../../lean/Conjectures/RamaniPortCost.lean) · [published hypothesis](../../lean/Conjectures/RamaniPortCost/Decomposition.lean) · [large row counts](../../lean/Conjectures/RamaniPortCost/Large.lean) · [formula for the product bound](../../lean/Conjectures/RamaniPortCost/Formula.lean) · [sparse graphs](../../lean/Conjectures/RamaniPortCost/Sparse.lean) · [four-row criterion](../../lean/Conjectures/RamaniPortCost/FourRows.lean) · [crown construction](../../lean/Conjectures/RamaniPortCost/Crown.lean) · [projective planes](../../lean/Conjectures/RamaniPortCost/Geometry.lean)
