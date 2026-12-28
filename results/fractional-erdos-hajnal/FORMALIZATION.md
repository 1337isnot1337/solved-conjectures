# Lean formalization: the fractional Erdős–Hajnal conjecture

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3332) with Claude Sonnet 5.6.

Source: [`FractionalErdosHajnal.lean`](../../lean/Conjectures/FractionalErdosHajnal.lean)
(namespace `FractionalErdosHajnal`). The written argument is in [PROOF.md](PROOF.md).

## What is proved

**Lean excerpt**

```lean
theorem exists_graph_kst_free_colorable (s t q : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), (q : ℝ) < fracChromaticNumber G ∧
      ∀ H : G.Subgraph, (completeBipartiteGraph (Fin s) (Fin t)).Free H.coe →
        H.coe.Colorable (s + 8)

theorem exists_graph_c4_free_colorable (q : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), (q : ℝ) < fracChromaticNumber G ∧
      ∀ H : G.Subgraph, (cycleGraph 4).Free H.coe → H.coe.Colorable 10

theorem not_moharWuConjecture (g : ℕ) (hg : 5 ≤ g) : ¬MoharWuConjecture g

theorem moharWuConjecture_three : MoharWuConjecture 3

theorem not_isBipartite_of_keepsFracChromatic {W : Type*} [Finite W] (F : SimpleGraph W)
    (h : KeepsFracChromatic F) : ¬F.IsBipartite

theorem keepsFracChromatic_iff_not_isBipartite (hS : SteinerOddGirth) {W : Type*} [Finite W]
    (F : SimpleGraph W) : KeepsFracChromatic F ↔ ¬F.IsBipartite
```

- Theorem 2 of the written proof, here for all $`s,t\ge1`$: for every $`q`$ there is a finite
  graph with fractional chromatic number greater than $`q`$ whose $`K_{s,t}`$-free subgraphs are
  all $`(s+8)`$-colourable.
- Theorem 1: the same with no four-cycle and ten colours.
- Conjecture 4 of Mohar and Wu is false for every girth $`g\ge5`$. It holds for $`g=3`$.
- If large fractional chromatic number always forces an $`F`$-free subgraph of large fractional
  chromatic number, then the finite graph $`F`$ is not bipartite.
- The converse of the previous item, under the hypothesis `SteinerOddGirth`.

## Definitions

- `fracChromaticNumber G` is the infimum of the total weight $`\sum_I w(I)`$ over nonnegative
  weights $`w`$ on independent sets that give every vertex total weight at least one. It is
  defined in the file. As checks, `fracChromaticNumber_top` shows that the complete graph on
  $`n`$ vertices has value $`n`$, and `fracChromaticNumber_le_of_colorable` shows that a graph
  with a proper colouring in $`n`$ colours has value at most $`n`$.
- Subgraphs are Mathlib's `SimpleGraph.Subgraph`, so they need not be induced. `Free` means that
  there is no copy, not necessarily induced. Girth is `egirth`, which is infinite for forests.
- `MoharWuConjecture g` says that for every real $`x\ge1`$ there is a real $`k`$ such that every
  graph on a set `Fin n` with fractional chromatic number at least $`k`$ has a subgraph of girth
  at least $`g`$ with fractional chromatic number at least $`x`$.
- `KeepsFracChromatic F` is the same statement for every real $`x`$, with "contains no copy of
  $`F`$" in place of the girth condition.

## The hypothesis taken from the literature

`SteinerOddGirth` is **not proved** in Lean. It says that for every odd $`g\ge5`$ and every real
$`x`$ there is $`k`$ such that every finite graph with fractional chromatic number at least $`k`$
has a subgraph with fractional chromatic number at least $`x`$ in which every odd cycle has length
at least $`g`$. This is a qualitative consequence of Theorems 1.5 and 1.6 of R. Steiner,
[*Locally bipartite subgraphs via multicolor Ramsey numbers*](https://arxiv.org/abs/2608.02522)
(arXiv version 2, an unrefereed preprint), which give an explicit bound on $`k`$. The statement was compared with those
two theorems. Steiner's proof uses superexponential lower bounds for multicolour Ramsey numbers
of odd cycles, which are not formalized here.

Among the theorems above, only `keepsFracChromatic_iff_not_isBipartite` takes this hypothesis,
and only its direction from "$`F`$ is not bipartite" uses it.

## Differences from the written proof

- The random choices are counted over the finite set of all choice functions.
- The case of the four-cycle is deduced from the $`K_{s,t}`$ version with $`s=t=2`$.
- The construction is applied with $`p=q+1`$ and $`16p^2`$ parts, and the base $`B`$ of the part
  sizes is taken to be $`2b`$ with $`b`$ large.
- Lemma 3 is used as a sparseness property of small vertex sets before each part; `lemma3_written`
  states it in the written form. The degree bound is only used for neighbours in earlier parts, so
  $`7m`$ replaces the maximum degree $`C-1+7m`$, where $`C=16p^2`$.

## Further statements

- `not_moharWu_at`: the conjecture fails already for each $`x\gt 10`$.
- `fracChromaticNumber_arcGraph_le_four`: line digraphs have fractional chromatic number at most four.

## Not covered

The case $`g=4`$ of the conjecture, which is a theorem of Mohar and Wu, and the version of the
characterization for the ordinary chromatic number (Nguyen and Walczak) are not formalized. The statement of the review page about Question 9.20 of Li (arXiv 2606.17901) is not formalized either.
