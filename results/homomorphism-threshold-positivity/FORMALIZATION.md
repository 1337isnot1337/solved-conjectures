# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3775) with Claude Opus 5.6.

All three theorems of the [written proof](PROOF.md), Lemma 4, Proposition 5 and the statement for families in Remark 2 are proved in Lean, without unproved hypotheses. The "only if" part of Theorem 2, which the written proof cites from Gishboliner, Hurley and Wigderson, is proved here too. Several constructions differ from the written ones, see below.

The main file is [HomomorphismThresholdPositivity.lean](../../lean/Conjectures/HomomorphismThresholdPositivity.lean). All names below are in the namespace `HomomorphismThresholdPositivity`. The axioms used are `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

- `homThreshold H` is $`\delta_{\hom}(H)`$: the infimum of all real $`\alpha\ge0`$ for which one finite $`H`$-free graph receives a homomorphism from every finite $`H`$-free graph $`G`$ with $`\delta(G)\ge\alpha|G|`$. It is the definition already used for the threshold of the gem in [GemHomThreshold/Basic.lean](../../lean/Conjectures/GemHomThreshold/Basic.lean), and so are the VC-dimension `graphVCDim` of a graph and the VC-bounded threshold `vcHomThreshold`.
- `famHomThreshold 𝓕₁ 𝓕₂` is $`\delta_{\hom}(\mathcal F_1;\mathcal F_2)`$ for two families of graphs. `famHomThreshold_single` proves that $`\delta_{\hom}(\{H\};\{H\})`$ is `homThreshold H`.
- `single H` is the family $`\{H\}`$, and `oddCycles ℓ` is the family $`\mathcal C_\ell`$ of the odd cycles $`C_3,\dots,C_\ell`$.
- "$`H`$-free" is Mathlib's `SimpleGraph.Free`: there is no subgraph isomorphic to $`H`$, induced or not.
- `IsOddGirth G g` says that $`g`$ is the least length of an odd cycle of $`G`$. `exists_isOddGirth` proves that every non-bipartite graph has an odd girth.

## Theorems

**Theorem 1.** If $`\chi(H)\ge3`$, then $`\delta_{\hom}(H)>0`$.

**Lean excerpt**

```lean
theorem theorem_one [Finite W] (hH : 3 ≤ H.chromaticNumber) : 0 < homThreshold H
```

**Theorem 2.** Let $`H`$ have odd girth $`g`$ and let $`\ell`$ be odd. Then $`\delta_{\hom}(\mathcal C_\ell;\{H\})>0`$ if and only if $`\ell\le g+2`$.

**Lean excerpt**

```lean
theorem theorem_two [Finite W] {g ℓ : ℕ} (hH : IsOddGirth H g) (hℓ : Odd ℓ) :
    0 < famHomThreshold (oddCycles ℓ) (single H) ↔ ℓ ≤ g + 2
```

`lower_bound` gives the lower bound $`1/(12n)`$ of the written proof for all $`\ell\le g+2`$, with one $`n\ge1`$ that depends only on $`H`$. `threshold_eq_zero` says that the threshold is $`0`$ for $`\ell\ge g+4`$.

**Theorem 3.** For every non-bipartite $`H`$ there is $`\gamma>0`$ such that for every $`M`$ there is an $`H`$-free graph $`G`$ of VC-dimension at most $`4`$ with $`\delta(G)\ge\gamma|G|`$ that has no homomorphism to an $`H`$-free graph on at most $`M`$ vertices.

**Lean excerpt**

```lean
theorem theorem_three [Finite W] (hH : ¬ H.Colorable 2) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ M : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), H.Free G ∧
      graphVCDim G ≤ 4 ∧ γ * Fintype.card V ≤ G.minDegree ∧
      ∀ (X : Type) [Fintype X] (F : SimpleGraph X), Fintype.card X ≤ M → H.Free F →
        IsEmpty (G →g F)
```

`vcHomThreshold_pos` deduces that the VC-bounded homomorphism threshold of every finite non-bipartite graph is positive (Remark 1).

Further statements:

- `lemma_four`: for every finite graph $`H`$ of odd girth $`g`$ there is a finite graph $`T`$ of odd girth $`g`$ such that every graph with a homomorphism from $`T`$ contains $`H`$. The target may be infinite.
- `proposition_five`: for a finite graph $`T`$ of odd girth $`g`$ and every $`M`$ there is a nonempty finite graph $`G`$ in which every odd cycle has length at least $`g+4`$, with $`\delta(G)\ge|G|/(12|T|)`$, such that a homomorphism from $`G`$ to a graph $`F`$ on at most $`M`$ vertices gives one from $`T`$ to $`F`$.
- `family_pos`: $`\delta_{\hom}(\mathcal F)>0`$ for every nonempty family $`\mathcal F`$ of finite non-bipartite graphs with bounded odd girths. `all_odd_cycles_eq_zero`: for the family of all odd cycles the threshold is $`0`$ (Remark 2).
- `exists_target`: for odd $`g`$ and $`\alpha>0`$ one finite $`\mathcal C_g`$-free graph receives a homomorphism from every finite $`\mathcal C_{g+4}`$-free graph $`G`$ with $`\delta(G)\ge\alpha|G|`$. This is the theorem of Gishboliner, Hurley and Wigderson that Theorem 2 needs.
- `oddCycles_le_homThreshold`: $`\delta_{\hom}(\mathcal C_g;\{H\})\le\delta_{\hom}(H)`$, the step from Theorem 2 to Theorem 1. `vcHomThreshold_le`: for non-bipartite $`H`$ the VC-bounded threshold is at most $`\delta_{\hom}(H)`$, so Theorem 3 also implies Theorem 1.
- `homThreshold_oddCycle_pos`: Theorem 1 for the odd cycles.

## Differences from the written proof

**The template.** The written proof takes a random hypergraph without short cycles. In Lean the vertices of $`T`$ are the increasing $`r`$-tuples of integers below a large $`N`$. Each vertex $`v`$ of $`H`$ has an offset $`a_v`$, a power of $`g`$, and two tuples are adjacent if they overlap like the windows at the offsets of two adjacent vertices of $`H`$. In a closed walk shorter than $`g`$ the offset differences add up to $`0`$. Then the arcs of $`H`$ in this sum are balanced, and since fewer than $`g`$ arcs form a bipartite graph, their number is even. Ramsey's theorem shows that a homomorphism from $`T`$ is injective on some copy of $`H`$.

**The Kneser graphs.** Proposition 5 uses shift graphs in their place, so Lovász's theorem is not needed. Ramsey's theorem shows that their chromatic number is unbounded. The half-spaces of the written proof are replaced by labellings of the integers with some integers marked. A tuple is joined to a labelling if the last mark up to its centre is at an even distance and no mark follows soon after the centre. An odd shift changes this parity. Each tuple is joined to at least a quarter of all labellings, which gives the same constant $`1/12`$.

**The sparse graph for Theorem 3.** The random graph is replaced by the graph on $`\mathbb F_q^2`$ in which $`(x,y)`$ and $`(x',y')`$ are adjacent if $`y+y'=xx'`$. It has no four-cycle, and any two disjoint sets $`A,B`$ with $`|A||B|\gt q^3`$ are joined by an edge. Only the edges over edges of the product of $`T`$ and a shift graph are kept, which excludes odd closed walks of length at most $`g`$.

**The upper bound in Theorem 2.** Take a maximal set of vertices of $`G`$ with pairwise disjoint neighbourhoods. It has at most $`1/\alpha`$ members, and a walk of length two leads from this set to every vertex. The type of a vertex records from which members there are walks of which lengths at most $`g+4`$. The graph of types is the target.

## Not covered

The hypergraph of Step 1 of Lemma 4, the chromatic number of Kneser graphs and the random graph are not formalized, since the Lean proof does not use them. The comparison with known chromatic thresholds in Remark 1 and in the section on earlier work is not formalized either.

## Files

- [Basic.lean](../../lean/Conjectures/HomomorphismThresholdPositivity/Basic.lean): definitions, odd cycles and odd closed walks
- [Ramsey.lean](../../lean/Conjectures/HomomorphismThresholdPositivity/Ramsey.lean): Ramsey's theorem for increasing tuples and equal windows
- [Template.lean](../../lean/Conjectures/HomomorphismThresholdPositivity/Template.lean): window graphs and Lemma 4
- [Shift.lean](../../lean/Conjectures/HomomorphismThresholdPositivity/Shift.lean): shift graphs and labellings
- [Dense.lean](../../lean/Conjectures/HomomorphismThresholdPositivity/Dense.lean): Proposition 5
- [Sparse.lean](../../lean/Conjectures/HomomorphismThresholdPositivity/Sparse.lean): the graphs for Theorem 3
- [Upper.lean](../../lean/Conjectures/HomomorphismThresholdPositivity/Upper.lean): the bounded target for the "only if" part of Theorem 2
