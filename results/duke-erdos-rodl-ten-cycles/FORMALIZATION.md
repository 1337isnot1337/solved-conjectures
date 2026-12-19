# Lean formalization of the ten-cycle threshold

The module is [`DukeErdosRodlTenCycles`](../../lean/Conjectures/DukeErdosRodlTenCycles.lean). It uses Mathlib's `SimpleGraph`, `Walk.IsCycle` and `edgeSet.ncard`. `TenCycleProperty H` says that every two distinct edges of $`H`$ lie on a common simple cycle of $`H`$ of length at most ten. `IncidentSixProperty H` says the same for distinct incident edges with length at most six. Every theorem below depends only on `propext`, `Classical.choice` and `Quot.sound`.

**The lower bound of the positive direction is complete, but its sharpness remark is only partly formalized. The negative direction is partial:** the deterministic counting argument is proved, but the sampled line construction is not.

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

The proof follows the written argument. It counts paths of length three with Jensen's inequality, discards paths without an alternative common neighbor, and deletes low-degree vertices to reach a core of minimum degree at least $`d/100`$ (`exists_core`, which takes a set $`S`$ maximizing $`2e(S)-2c\lvert S\rvert`$ with $`c=d/100`$; no vertex of such a maximizer has degree below $`c`$ in $`S`$). It then averages exactly over all $`2^n`$ two-colourings, selects the two-center routing structure, and checks the case analysis of the routing lemma (`Routing.cycles`).

**Sharpness (Section 4) is partial.** `tenCycle_edges_le_of_components` formalizes only its structural step. If every connected component of $`G`$ has at most $`s`$ vertices, every subgraph with the ten-cycle property has at most $`s^2`$ edges. The explicit disjoint-clique host graph and its edge count are not formalized.

## Negative direction

`diam5_twoConn_of_tenCycle` proves the reduction used in [the construction](negative.md). If $`H`$ has the ten-cycle property and at least two edges, any two non-isolated vertices are joined by a walk of length at most five. No single vertex separates two other non-isolated vertices.

`negative_core` formalizes Sections 3 and 4 for an abstract line system `pts : Λ → Finset P`. The lines have $`r`$ points, two lines share at most one point, and there is no triangle of lines. `incGraph pts c` is the incidence graph with $`c`$ copies of each point. Sampling properties 1–4 of Section 2 enter as the hypotheses `hP1`–`hP4`, with heavy threshold $`\theta`$ and $`rB\le\theta`$. Like the written properties 3 and 4, `hP3` and `hP4` are stated for retained lines; `hP4` can only hold when $`K_4\ge2`$, which is the case for the intended $`K_4=r^3`$ with $`r\ge2`$, so the theorem is vacuous for $`K_4\le1`$. Every subgraph $`H`$ with `Diam5 H` and `TwoConn H` then satisfies

```math
e(H)\le c\,(C D_2+2r\cdot K_4 r\theta).
```

`negative_core_tenCycle` gives the same bound for subgraphs with the ten-cycle property. With the paper's choices $`c=D/r`$, $`D_2=2D`$, $`C=10k^2`$, $`K_4=r^3`$ and $`\theta=D/r^7`$, the bound is the written estimate $`(2CD+2D/r^2)D/r`$. The proof formalizes Claims 1–3, the bound on active lines without heavy points, the uniqueness of heavy-point lines at nonheavy points, the second-neighbour argument and the final incidence count.

**Not formalized:**

- the digit-sphere line family and its linear, triangle-free properties (Section 1);
- the probabilistic sampling that establishes properties 1–4 (Section 2);
- the choice of parameters and the extension to all graph orders and exponents $`1/2\lt\beta\lt1`$ (Section 5).

The power-loss theorem for $`\beta\gt1/2`$ is therefore **not** kernel-checked. Only its deterministic core is checked, conditional on the stated sampling properties.

## Checking

```text
cd lean
lake env lean -DwarningAsError=true Conjectures/DukeErdosRodlTenCycles.lean
lake build Conjectures.DukeErdosRodlTenCycles
```
