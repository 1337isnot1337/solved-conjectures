# Lean formalization of the ten-cycle threshold

[`TenCycleResult`](../../lean/Conjectures/TenCycleResult.lean) imports the proofs for both sides of the threshold. The declarations are in the `DukeErdosRodlTenCycles` namespace. They cover both $`m=\lceil n^{2-\beta}\rceil`$ and $`m=\lfloor n^{2-\beta}\rfloor`$.

The [cycle definitions](../../lean/Conjectures/DukeErdosRodlTenCycles.lean) use Mathlib's `SimpleGraph` and `Walk.IsCycle`. In `TenCycleProperty H`, every two distinct edges of $`H`$ lie on a common simple cycle of $`H`$ of length at most ten. `IncidentSixProperty H` requires a cycle of length at most six for each distinct incident pair. The witnesses use only edges of $`H`$. The number of edges is `H.edgeSet.ncard`.

## Positive direction

`positive_theorem` formalizes Sections 1–3 of [the positive proof](positive.md) with explicit constants. Here $`N_0=10^9`$. If $`n\ge N_0`$ and $`d=e(G)/n\ge0.99\sqrt n`$, then $`G`$ has a bipartite subgraph $`H`$ with at least $`d^2/50`$ edges and both cycle properties.

**Lean excerpt**

```lean
theorem positive_theorem : ∃ N₀ : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    N₀ ≤ Fintype.card V →
    0.99 * Real.sqrt (Fintype.card V) ≤ (G.edgeSet.ncard : ℝ) / Fintype.card V →
    ∃ H : SimpleGraph V, H ≤ G ∧ H.Colorable 2 ∧
      ((G.edgeSet.ncard : ℝ) / Fintype.card V) ^ 2 / 50 ≤ H.edgeSet.ncard ∧
      TenCycleProperty H ∧ IncidentSixProperty H
```

`positive_threshold_ceil β` and `positive_threshold_floor β` hold for every real $`0\lt\beta\le1/2`$. For $`e(G)=\lceil n^{2-\beta}\rceil`$ they give at least $`n^{2-2\beta}/50`$ retained edges. For $`e(G)=\lfloor n^{2-\beta}\rfloor`$ they give at least $`n^{2-2\beta}/100`$, for all $`n`$ beyond a threshold that depends on $`\beta`$.

To obtain a core of minimum degree at least $`d/100`$, `exists_core` maximizes $`2e(S)-2c\lvert S\rvert`$ with $`c=d/100`$. Removing a vertex of degree less than $`c`$ would increase that expression. The proof counts paths of length three in the core and discards paths without an alternative common neighbor. Averaging over first edges selects the two centers. A second average, over all $`2^n`$ two-colorings, produces the bipartition for the routing lemma `Routing.cycles`.

For sharpness, [`Sharp.sharp`](../../lean/Conjectures/TenCycleSharp.lean) starts with disjoint cliques of order $`\lceil4d\rceil`$ and isolated vertices, where $`d=m/n`$. If $`1\le d\le n/10`$, there are enough edges to keep exactly $`m`$. Every subgraph satisfying `TenCycleProperty` has at most $`25d^2`$ edges, since all its edges must lie in a single component. [`Sharp.optimal`](../../lean/Conjectures/TenCycleOptimal.lean) gives the bound $`100n^{2-2\beta}`$ for either rounding and all sufficiently large $`n`$.

## Negative direction

For each fixed $`1/2\lt\beta\lt1`$, [`negative_density`](../../lean/Conjectures/TenCycleResult.lean) gives a single $`\eta>0`$ that works for all sufficiently large $`n`$. For either rounding there is a bipartite graph $`G`$ with exactly $`n`$ vertices and $`m`$ edges in which

```math
e(H)\le 4(m/n)^2 n^{-\eta}
```

for every subgraph $`H`$ satisfying `TenCycleProperty H` or both `Diam5 H` and `TwoConn H`. The latter conditions mean that any two non-isolated vertices are at distance at most five and no single vertex separates two other non-isolated vertices. They impose no minimum vertex count. The lemma `diam5_twoConn_of_tenCycle` gives both conditions from `TenCycleProperty` when there are at least two edges.

### Constructing the example

The [written proof](negative.md) encodes line coordinates as digits. [`Sample.supply`](../../lean/Conjectures/TenCycleSupply.lean) uses vectors directly and varies the side length of the box of intercepts. Each line contains $`r`$ points. Two distinct lines share at most one point, and three lines cannot meet pairwise at three different points.

[`Sample.keep`](../../lean/Conjectures/TenCycleUnion.lean) proves that one sample has enough lines and satisfies all four [sparsity conditions](../../lean/Conjectures/TenCycleSubfamily.lean) at once. Call a retained line meeting two disjoint lines a connector for that pair. With $`D=r^{k(k-2)-21}`$ and the connector bound $`C`$ from the [parameter choice](../../lean/Conjectures/TenCycleParameters.lean), the retained lines satisfy the following bounds.

1. Each point belongs to at most $`2D`$ lines.
2. For distinct points $`a,b`$, fewer than $`D/r^{12}`$ other points $`z`$ join them by two distinct lines through $`a,z`$ and $`z,b`$.
3. Two disjoint lines have at most $`C`$ connectors.
4. Among any $`r^3`$ pairwise disjoint lines, some pair has no connector.

The deterministic bounds `negative_core` and `negative_core_tenCycle` take these properties as hypotheses. [`Sample.control`](../../lean/Conjectures/TenCycleCost.lean) applies them with $`c=D/r`$ copies of each point and heavy-point threshold $`D/r^5`$. This gives $`e(H)\le c(2C+2)D`$. The written proof uses $`D/r^7`$ instead.

[`Sample.witness`](../../lean/Conjectures/TenCycleWitness.lean) removes at most $`c`$ lines to fix the vertex count modulo $`c`$, then adds unused points. [`Sample.construct`](../../lean/Conjectures/TenCycleConclude.lean) trims the incidence graph to the required edge count. The [parameter estimates](../../lean/Conjectures/TenCycleParameters.lean) ensure that this works at every sufficiently large order. [`negative_threshold`](../../lean/Conjectures/TenCycleNegative.lean) bounds the retained edge count by $`n^{2-2\beta-\eta}`$ before `negative_density` expresses it in terms of $`m/n`$.

## Verification

The [issue record](https://github.com/1337isnot1337/solved-conjectures/issues/1484#issuecomment-7879980249) reports strict Lean elaboration of the sharpness and power-loss theorems at [`7b533f424`](https://github.com/1337isnot1337/solved-conjectures/commit/7b533f42482761db14936d778110f51b326e7a9c). The separate eight-cycle obstruction cited in the [overview](README.md) lies outside this formalization. The optimal order for $`1/2\lt\beta\lt1`$ remains open.

To build the proofs from the repository root, run

```sh
cd lean
lake build Conjectures.TenCycleResult
```
