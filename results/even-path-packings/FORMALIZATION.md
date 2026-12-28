# Lean formalization of the results on packings of even paths

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3673) with Claude Opus 5.6.

The Lean development proves both theorems of [the written proof](PROOF.md), including the case $`k=1`$, and the negative answer to the question about trees. No published result is assumed. The case $`k=5`$ is open and is not treated.

The final statements are in the [main module](../../lean/Conjectures/EvenPathPackings.lean), in the namespace `EvenPathPackings`.

## Definitions

The definitions are in [Basic.lean](../../lean/Conjectures/EvenPathPackings/Basic.lean).

- `DegenerateLE G d` says that every nonempty subgraph of `G` has a vertex of degree at most `d` in that subgraph. Subgraphs are Mathlib's `SimpleGraph.Subgraph`. `degeneracy G` is the least such `d`. `degenerateLE_iff_induced` shows that it is enough to test induced subgraphs, as in the source paper.
- `IsMaximalPacking G n C` says that `C` is a finite set of Mathlib walks in `G`, each of them a path with `n` edges, that different members have no common edge, and that `G` with all edges of `C` deleted contains no path with `n` edges. A path with at least one edge and its reverse have the same edges, so `C` contains at most one of them.
- `endCount C x` is the number of paths of `C` that have `x` as an end.
- `EvenPathConjecture k` is the statement of Füredi, Riet and Tyomkyn for one value of $`k`$. The constant is a real number, and the graphs are all simple graphs on finite types in `Type`, which covers every finite graph up to isomorphism. The conjecture concerns $`k\ge1`$.

**Lean excerpt**

```lean
def EvenPathConjecture (k : ℕ) : Prop :=
  ∃ c : ℝ, ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    ∃ C : Finset (Σ u v : V, G.Walk u v), IsMaximalPacking G (2 * k) C ∧
      ∀ x, (endCount C x : ℝ) ≤ c * degeneracy G
```

## Theorems

- `exists_counterexample` is Theorem 1. For all $`k\ge6`$ and $`m\ge2`$ there is a bipartite graph of degeneracy exactly $`2`$ with $`k(m+1)`$ vertices such that every maximal collection of edge-disjoint paths of length $`2k`$ has a vertex that is an end of at least $`(m-1)/4`$ paths.
- `evenPathConjecture_false` says that the conjecture is false for every $`k\ge6`$, and `evenPathConjecture_bipartite_false` says the same for the statement restricted to bipartite graphs.
- `evenPathConjecture_true` is Theorem 2: the conjecture is true for $`1\le k\le4`$. The version `exists_maximalPacking` has the explicit constant `pathConst k`.
- `pathGraph_treePackingStatement_false` says that for $`k\ge6`$ the path of length $`2k`$ is a tree with even distances between its leaves for which the corresponding packing statement fails. `tree_question_negative` concludes that the packing statement does not hold for all such trees with at least one edge. The one-vertex tree is excluded because the packing statement fails for it for a trivial reason (`treePackingStatement_unit_false`). Here a copy of a tree is a subgraph isomorphic to it, and a leaf of a copy is a vertex of degree one in the copy.

**Lean excerpt**

```lean
theorem evenPathConjecture_false {k : ℕ} (hk : 6 ≤ k) : ¬ EvenPathConjecture k

theorem evenPathConjecture_true {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) : EvenPathConjecture k

theorem tree_question_negative :
    ¬ ∀ (W : Type) [Finite W] [Nontrivial W] (T : SimpleGraph W), T.IsTree →
      EvenLeafDistances T → TreePackingStatement T
```

## How the proof is organized

- [Levels.lean](../../lean/Conjectures/EvenPathPackings/Levels.lean) and [Counter.lean](../../lean/Conjectures/EvenPathPackings/Counter.lean) contain the counterexample. The written proof allows any $`A,B\ge2`$ with $`k=A+B+2`$. Lean uses $`A=2`$, which covers every $`k\ge6`$. A vertex is a pair of a level and a link number. The levels along a path of length $`2k`$ change by one at each step and can turn only at hubs. `LevelSeq.cases` shows that there are only four such level sequences. This replaces the count of edges in each block, and it gives the claim that exactly one end is the first or the last hub (`chain_ends`).
- [Tree.lean](../../lean/Conjectures/EvenPathPackings/Tree.lean) transfers the counterexample to copies of a path as subgraphs.
- [Stages.lean](../../lean/Conjectures/EvenPathPackings/Stages.lean) contains the orientation, the greedy choice of paths in the two stages, and the rules (P0), (P1) and (P2).
- [Extract.lean](../../lean/Conjectures/EvenPathPackings/Extract.lean) contains the selection argument of Lemma 3. It chooses a common vertex together with its position, so the random labels of the written proof are not needed. The constant $`N_k`$ differs from the written one for this reason.
- [Pattern.lean](../../lean/Conjectures/EvenPathPackings/Pattern.lean) contains the case analysis of Proposition 4. A finite check in the Lean kernel goes through all patterns $`(J,S)`$ for $`k=2,3,4`$ and finds a path that breaks one of the three rules. The paths are those of the written proof.
- [Links.lean](../../lean/Conjectures/EvenPathPackings/Links.lean) combines these parts into Proposition 4, and [Positive.lean](../../lean/Conjectures/EvenPathPackings/Positive.lean) proves Theorem 2.

The written proof cites Füredi and Lehel for $`k=1`$. In Lean this case follows from the same two stages: rule (P2) for a path of length $`0`$ says that no vertex is heavy after the first stage.

## Not covered

- The case $`k=5`$, and the remark in the written proof about patterns for $`k=5`$.
- The remark of the source paper that odd lengths fail.

The proofs use no `sorry`, no additional axioms and no native computation. The axioms used are `propext`, `Classical.choice` and `Quot.sound`.
