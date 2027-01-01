# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this Lean formalization with Claude Opus 5.6 in [#4001](https://github.com/1337isnot1337/solved-conjectures/pull/4001). See [Krill’s questions on trees](https://arxiv.org/pdf/2411.02561v1#page=3).

The Lean development proves Theorems A, B, C and D of [PROOF.md](PROOF.md), and with them the answers to Problems 1.13, 1.16, 1.17, 1.18 and 1.21. No published theorem is assumed. The theorem of Shelah on rooted trees (Lemma 2.3), the facts from Krill's paper that the written proof uses, and the strong inaccessibility of $`\kappa(\omega)`$ are proved in Lean.

All names are in the namespace `KrillTreeErdosPosa`.

## Main statements

- `theoremA` is the equivalence of the six statements of Theorem A, in the order of the written proof, for every infinite cardinal $`\kappa`$. The two supplements are `kappaEPP_of_arrow` (if the partition relation holds for $`\kappa`$, every tree has the $`\kappa`$-EPP) and `properSelf_of_erdos` (every tree of size at least $`\kappa(\omega)`$ is a proper subgraph of itself).
- `theoremB` says that, for uncountable $`\kappa`$, there is a rayless tree of size $`\kappa`$ that is not a proper subgraph of itself if and only if $`\kappa\lt\mathfrak r`$. `theoremB_isInaccessible` says that $`\mathfrak r`$ is strongly inaccessible if it exists. `theoremB_lt` says that $`\mathfrak r`$ exists and is smaller than $`\kappa(\omega)`$ if $`\kappa(\omega)`$ exists.
- `theoremC` gives, for infinite $`\mu\lt\kappa`$ with $`\mu\lt\kappa(\omega)`$, a rayless tree of size $`\kappa`$ with the $`\kappa`$-EPP but neither the $`\mu`$-EPP nor the EPP. `theoremC_aleph0` is the case $`\mu=\aleph_0`$, which needs no hypothesis on $`\kappa(\omega)`$.
- `theoremD_one`, `theoremD_two` and `theoremD_three` are the three parts of Theorem D.

**Lean excerpt**

```lean
theorem theoremA {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    List.TFAE [¬ Arrow κ,
      ∃ (V : κ.out → Type u) (G : ∀ i, SimpleGraph (V i)), (∀ i, #(V i) = κ) ∧
        (∀ i, (G i).IsTree) ∧ (∀ i, Rayless (G i)) ∧ Antichain G,
      ∃ (V : κ.out → Type u) (G : ∀ i, SimpleGraph (V i)), (∀ i, (G i).IsTree) ∧ Antichain G,
      ∃ (V : Type u) (G : SimpleGraph V), G.IsTree ∧ Rayless G ∧ ¬ KappaEPP κ G,
      ∃ (V : Type u) (G : SimpleGraph V), G.IsTree ∧ ¬ KappaEPP κ G,
      ∃ (V : Type u) (G : SimpleGraph V), G.IsTree ∧ #V = κ ∧ ¬ ProperSelf G]
```

## Answers to the problems

- `problem_1_13`, `problem_1_16` and `problem_1_17` say that, for an infinite cardinal $`\kappa`$, the trees in question exist exactly for $`\kappa\lt\kappa(\omega)`$. In Problem 1.17 these are $`\kappa`$ trees of size at most $`\kappa`$.
- `problem_1_13_iff`, `problem_1_16_iff` and `problem_1_17_iff` say that each problem has a positive answer for all uncountable cardinals if and only if there is no $`\omega`$-Erdős cardinal.
- `problem_1_18_epp` and `problem_1_18_antichain` say that requiring rayless trees changes nothing in Problems 1.13 and 1.17. `problem_1_18_properSelf` is the difference for Problem 1.16: if $`\kappa(\omega)`$ exists, trees as in Problem 1.16 exist for all uncountable cardinals below it, but from some strongly inaccessible cardinal below it on there are no rayless ones.
- `problem_1_21` says that for infinite $`\mu\lt\kappa`$ neither of the $`\kappa`$-EPP and the $`\mu`$-EPP implies the other, and neither of the $`\kappa`$-EPP and the EPP implies the other, for graphs of size $`\kappa`$. `problem_1_21_finite` is a countably infinite graph with the $`\aleph_0`$-EPP but not the EPP.
- `problem_1_21_not_equivalent` covers the strict case $`\mu\lt\kappa`$. [Problem 1.21](https://arxiv.org/pdf/2411.02561v1#page=5) also allows equality. The integration corollary `problem_1_21_not_equivalent_le` covers all infinite $`\mu\le\kappa`$.
- For each infinite $`\kappa`$, `exists_kappaEPP_not_EPP` gives a graph of size $`\kappa`$ with the $`\kappa`$-EPP that fails the finite EPP. It uses `problem_1_21_finite` at $`\aleph_0`$ and the first witness of `problem_1_21` with $`\mu=\aleph_0`$ above it. The same graph rules out the three-way equivalence even when $`\mu=\kappa`$.
- `tree_separation_iff` says that, for infinite $`\mu\lt\kappa`$, a tree of size $`\kappa`$ with the $`\kappa`$-EPP but neither the $`\mu`$-EPP nor the EPP exists exactly if $`\mu\lt\kappa(\omega)`$.

OpenAI Codex and Cinna Davis added the two corollaries `exists_kappaEPP_not_EPP` and `problem_1_21_not_equivalent_le` during integration.

## Definitions

- Graphs are `SimpleGraph`s and trees are Mathlib's `IsTree`. Vertex sets and cardinals belong to one universe, which is arbitrary. So "every tree" and "every graph" mean those with vertices in this universe.
- `Arrow κ` is the relation $`\kappa\to(\omega)^{\lt\omega}_2`$, and `IsErdosCardinal lam` says that `lam` is the least cardinal with it. `not_arrow_iff` says that the relation fails for $`\kappa`$ exactly if $`\kappa`$ is smaller than $`\kappa(\omega)`$ or $`\kappa(\omega)`$ does not exist.
- `KappaEPP κ G` and `EPP G` are the two Erdős–Pósa properties of Section 1 of the written proof. Copies are Mathlib's `SimpleGraph.Copy`, injective maps that send edges to edges.
- `ProperSelf G` says that some copy of `G` in itself is not surjective. `Antichain G` says that no member of the family `G` embeds in another member. `Rayless G` says that there is no one-way infinite path.
- `RV κ` is the statement $`\mathrm{RV}(\kappa)`$ for rayless trees with chosen roots. `IsFirstRV ρ` says that `ρ` is the cardinal $`\mathfrak r`$, the least regular uncountable cardinal with this property.

## Steps of the proof

- `exists_increasing_branches` is Lemma 2.3, for branches of one rooted forest of any size.
- `exists_antichain` is Theorem 3.1.
- `exists_host` and `join_not_epp` are Lemma 4.1 for connected graphs and arbitrary chosen vertices. `exists_tree_not_epp` is the version for trees.
- `tame_of_erdos` is Lemma 5.1. `exists_disjoint_copies` and `kappaEPP_of_tame` are Theorem 5.2.
- `RT.rigid_mk` is Lemma 7.1. Rayless rooted trees are modelled by the inductive type `RT` here, and `exists_code` shows that every rayless rooted tree is isomorphic to an element of it.
- `exists_connected_host` is the fact used in the proof of Theorem D. For regular uncountable cardinals the graphs come from disjoint stationary sets, the singular case is reduced to this one, and for $`\aleph_0`$ the trees of Theorem 3.1 are used.
- `kappaEPP_withIsolated` says that a graph with fewer than $`\kappa`$ vertices, together with $`\kappa`$ isolated vertices, has the $`\kappa`$-EPP. `kappaEPP_manyCopies` and `epp_manyCopies` say that a union of $`\mu`$ copies of one graph, for infinite $`\mu`$, has the $`\rho`$-EPP for all infinite $`\rho\le\mu`$ and the EPP.

## Differences from the written proof

Section 2 of the written proof uses Skolem hulls and elementary maps. Lemmas 2.1 and 2.2 are not formalized in this form. The Lean proof works with increasing sequences for which countably many properties, each depending on finitely many terms, do not change when the first term is dropped. `exists_homogeneous_family` takes the place of Lemma 2.1 and `exists_family_bLe` that of Lemma 2.2. `exists_descent` takes the place of the least ordinal that an elementary map moves.

For (2) ⇒ (6) of Theorem A, `chain_rigid` uses a variant of Krill's tree, in which the members of the antichain are joined by paths of length two. The connected graphs for Theorem D are built from an antichain of connected graphs with Lemma 4.1, in place of the graphs from Krill's paper.

## Not covered

- The statements about provability in ZFC and the model $`V_\lambda`$. In their place, `problem_1_18_properSelf` states what holds below $`\kappa(\omega)`$.
- Lemmas 2.1 and 2.2 as statements about elementary maps.
- Whether the EPP implies the $`\aleph_0`$-EPP for infinite graphs. The written proof leaves this open.

## Sources

- [Answers to the problems](../../lean/Conjectures/KrillTreeErdosPosa.lean)
- [Definitions](../../lean/Conjectures/KrillTreeErdosPosa/Defs.lean)
- [Theorems A and C](../../lean/Conjectures/KrillTreeErdosPosa/TreeTheorems.lean)
- [Theorem B](../../lean/Conjectures/KrillTreeErdosPosa/TheoremB.lean)
- [Theorem D](../../lean/Conjectures/KrillTreeErdosPosa/TheoremD.lean)
- [The first Erdős cardinal](../../lean/Conjectures/KrillTreeErdosPosa/Partition.lean)
- [Shift-invariant sequences](../../lean/Conjectures/KrillTreeErdosPosa/Shift.lean)
- [Embeddings from sequences](../../lean/Conjectures/KrillTreeErdosPosa/Game.lean)
- [Tame trees](../../lean/Conjectures/KrillTreeErdosPosa/Tame.lean)
- [Graphs without the property](../../lean/Conjectures/KrillTreeErdosPosa/Glue.lean)

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
