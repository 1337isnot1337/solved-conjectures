# Lean formalization

The written result in [PROOF.md](PROOF.md) is formalized in [PachRazSolymosiRigidity.lean](../../lean/Conjectures/PachRazSolymosiRigidity.lean). All names below are in the namespace `PachRazSolymosiRigidity`. The module contains no `sorry`, custom axiom or `native_decide`.

## What the definitions model

A framework is a `SimpleGraph V` with a placement `p : V → EuclideanSpace ℝ (Fin 2)`. `SameBars G p q` says that `q` gives every bar the length it has under `p`.

* `Flexible G p`: every neighbourhood of `p` contains such a `q` that changes the distance between some pair of vertices.
* `Rigid G p`: all such `q` close enough to `p` preserve every pair distance. `rigid_iff_not_flexible` proves that this is the negation of `Flexible`.

Rigidity is that of the given placement, not generic rigidity. A subframework is any `G.Subgraph`, not necessarily induced, with the inherited placement.

## The theorem

**Lean excerpt**

```lean
theorem dense_flexible_frameworks (m : ℕ) (hm : 2 ≤ m) :
    ∃ (G : SimpleGraph (Fin (4 * m))) (p : Fin (4 * m) → Plane),
      Function.Injective p ∧ G.Colorable 2 ∧
      G.edgeSet.ncard = 2 * m ^ 2 + 2 * m ∧
      (∀ v, ¬ Collinear ℝ (p '' G.neighborSet v)) ∧
      (∀ v x y, G.Adj v x → G.Adj v y → x ≠ y →
        ¬ Collinear ℝ ({p v, p x, p y} : Set Plane)) ∧
      ∀ H : G.Subgraph, 3 ≤ H.verts.ncard →
        Flexible H.coe (fun v => p v.val)
```

This has the same statement as the [mission goal](../../integrations/prove2me/missions/pach-raz-solymosi-rigidity/goal.lean), which it therefore proves.

## The statements of the source

`DenseRigidity β` says that there are $`C>0`$ and $`N`$ such that every injectively placed framework on $`n\ge N`$ vertices, with at least $`Cn^\beta`$ bars and no vertex having all its neighbours on a line, has a rigid subframework on at least four vertices. Assuming injectivity only weakens the statement being refuted.

* `not_denseRigidity`: `DenseRigidity β` is false for every $`\beta\lt 2`$.
* `not_conjecture7`: `¬ DenseRigidity (7 / 6)`.
* `not_theorem5`: `¬ ∀ α : ℝ, 1 / 2 < α → DenseRigidity (1 + α)`, refuted at $`\alpha=3/4`$.
* `edge_ratio_tendsto`: $`(2m^2+2m)/(4m)^{7/6}`$ tends to infinity.

## Steps of the written proof

* `flexible_of_moves` is the criterion for triangle-free frameworks in which every non-edge of the whole graph can be moved.
* `norm_sq_bar` and `norm_class_ne` cover the Dixon motion, the latter for every time $`t\ne 0`$ with $`\lvert t\rvert\lt 1`$.
* `norm_add_rot_frequently_ne` is the sinusoid argument, including a stationary starting angle.
* `two_injective`, `eventually_injective`, `two_bars` and `two_neighbors` give the properties of the placement.

## Product construction

`product_frameworks` holds for all $`k\ge 2`$ and $`m\ge 2`$. There is an injective placement of the graph `prodGraph k m` with the following properties.

* The graph is bipartite, has $`(2m)^k`$ vertices, all of degree $`km`$, and twice its number of edges is $`km(2m)^k`$.
* No two bars at a vertex are collinear.
* Every collinear set of points contains the images of at most $`m+k-1`$ neighbours of any vertex, and no neighbourhood is collinear.
* Every subframework on at least three vertices is flexible.

`prod_edges_rpow` gives the edge count $`\tfrac k4 n^{1+1/k}`$. `product_six` is the case $`k=6`$, with $`\tfrac32 n^{7/6}`$ edges and at most a fraction $`(m+5)/(6m)`$ of each neighbourhood on a line. `fraction_tendsto` shows that this fraction tends to $`1/6`$.

The placement is the one in the written proof. The angles are chosen differently: `exists_angles` takes $`\theta_h=h\alpha`$ for a suitable $`\alpha`$, excluding a countable set of values. The line bound is proved by showing that only one coordinate can have two neighbours on a given line.

## Scope and source comparison

* `two_collinear_triple`: for $`m\ge 3`$ the two-copy placement has three collinear vertices.
* `two_bar_lengths`: for $`m\ge 2`$ there are bars of different lengths.
* `unit_neighbors_on_line`: in an injective unit embedding no three distinct neighbours of a vertex are collinear.

Of the deduction in [SOURCES.md](SOURCES.md) that passes from three to four vertices, the elementary steps are formalized. `exists_bipartite_half` gives a bipartite subgraph with at least half the edges. `flexible_of_three` and `four_le_of_rigid` show that a rigid triangle-free subframework of an injective framework cannot have exactly three vertices. `Rigid.mono` shows that adding bars preserves rigidity.

`displacement_a`, `displacement_b` and `rulings` check the displacement formulas and the identity $`4XY=tZ`$ for the two families of line coordinates.

## Not covered

* The theorem of Raz and Solymosi on frameworks in general position, and its examples, are prior published results. They are neither proved nor assumed here.
* The identification of the points in `rulings` with the lines of the source's line coordinates is not modelled, nor is the discussion of where the source's proof needs general position.
* The literature search and the comparison of source versions are not mathematical statements.

## Checking

From the `lean` directory:

```bash
lake build Conjectures.PachRazSolymosiRigidity
```

The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Further claims of the written pages

| Lean lemmas | Statement |
|---|---|
| `dist_a`, `dist_b`, `denominator_strictMono` | the within-class distance formulas and the monotone denominator |
| `two_squares`, `two_sameBars`, `matching_length`, `two_eventually_injective`, `two_motion` | the two copies lie in their squares, keep all bars under the motion and stay injective for small parameters |
| `slope_original`, `slope_matching`, `copy_neighbors_on_axis`, `cross_identity`, `two_edge_split` | bar slopes, neighbours on the axes, the cross-distance identity and the edge count split |
| `prod_nb_line`, `prod_nb_collinear`, `prod_other_line`, `prod_collinear_triple`, `prod_bar_lengths` | neighbours on lines and the unequal bar lengths in the product examples |
| `half_density`, `four_of_razSolymosi` | the density comparison and the passage from three to four vertices, with the Raz–Solymosi theorem as a stated hypothesis |
