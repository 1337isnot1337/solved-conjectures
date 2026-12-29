# Lean formalization: a universal graph for Euler genus g

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3811) contributed the Lean formalization with Claude Opus 5.6. The written proof is by Claude and Cinna Davis.

The Lean proof covers the theorem, the four lemmas and the answer to the question in [PROOF.md](PROOF.md). It assumes no published theorem.

- [Main file](../../lean/Conjectures/AcyclicGenusUniversal.lean)
- [Definitions](../../lean/Conjectures/AcyclicGenusUniversal/Defs.lean)
- [Lemma 1](../../lean/Conjectures/AcyclicGenusUniversal/Gluing.lean)
- [Lemma 2](../../lean/Conjectures/AcyclicGenusUniversal/Order.lean)
- [Lemmas 3 and 4](../../lean/Conjectures/AcyclicGenusUniversal/Genus.lean)
- [Upper bound for a(g)](../../lean/Conjectures/AcyclicGenusUniversal/Bound.lean)

All names below are in the namespace `AcyclicGenusUniversal`.

## Definitions

- `IsAcyclicColoring G c`: `c` is a proper colouring and no cycle of `G` has at most two colours. `acyclicChromaticNumber G` is the least number of colours, or infinity.
- `IsClosedIn G c S`: no path with at most two colours has two different ends in `S`, at least one inner vertex, and no inner vertex in `S`. `HasClosedFiltration G c`: there is an increasing sequence of finite closed sets that covers the graph.
- `EulerGenusAtMost G g`, for finite graphs: `G` is a subgraph of a finite connected graph with a cellular embedding in a closed surface, orientable or not, of Euler genus at most `g`. Cellular embeddings are described by flags. The definition is the one of [the formalization on tree-independence number](../../lean/Conjectures/TreeAlphaFragileIndependenceDegeneracy/Surface.lean).
- `GenusAtMost G g`, for finite and infinite graphs: all subgraphs induced on finite vertex sets have Euler genus at most `g`. For finite graphs this is the same as `EulerGenusAtMost G g` (`genusAtMost_iff`). A countable graph that embeds in a surface of Euler genus `g` satisfies this condition, so the theorem below applies to it. This step is not part of the Lean proof, which does not define topological embeddings in surfaces. By `genusAtMost_iff_contained` it makes no difference whether all finite subgraphs or only the induced ones are required to have Euler genus at most `g`. The complete graph on eight vertices has Euler genus at least 2 (`two_le_genus_eight`). `IsPlanar G` is the case `g = 0`.
- `maxAcyclic g` is the number $`a(g)`$, the largest acyclic chromatic number of a finite graph of Euler genus at most $`g`$. `isGreatest_maxAcyclic` proves that the maximum exists.

## Main results

- `exists_universal`: for every $`g`$ there is a countable graph with acyclic chromatic number at most $`a(g)+21`$ that contains every finite or countable graph of Euler genus at most $`g`$ as an induced subgraph.
- `maxAcyclic_le_of_contains`: a graph that contains every finite graph of Euler genus at most $`g`$ has acyclic chromatic number at least $`a(g)`$.
- `exists_universal_planar`: there is a countable graph with acyclic chromatic number at most 21 that contains every finite or countable planar graph as an induced subgraph.
- `maxAcyclic_le_rpow`: $`a(g)\le 2112\,g^{4/7}`$ for $`g\ge1`$. This is the upper bound of Alon, Mohar and Sanders, with an explicit constant.
- `universal_bounds`: for every $`g`$ one countable graph contains all these graphs and has acyclic chromatic number between $`a(g)`$ and $`a(g)+21`$.
- `question_answer`: there is a function $`f`$ with $`f(g)=O(g^{4/7})`$ and $`f(g)=o(g)`$ such that for every $`g`$ some countable graph with acyclic chromatic number at most $`f(g)`$ contains every finite or countable graph of Euler genus at most $`g`$ as an induced subgraph.

**Lean excerpt**

```lean
theorem exists_universal (g : ℕ) :
    ∃ (U : Type) (_ : Countable U) (Γ : SimpleGraph U),
      acyclicChromaticNumber Γ ≤ (maxAcyclic g + 21 : ℕ) ∧
      ∀ (V : Type u) [Countable V] (G : SimpleGraph V), GenusAtMost G g → Nonempty (G ↪g Γ)
```

## Lemmas

- `lemma_one` is Lemma 1 (gluing), for an arbitrary class of finite or countable graphs. The proof is the written one, with chains of closed sets.
- `lemma_two` is Lemma 2: every finite or countable planar graph has an acyclic colouring with 21 colours that has a closed filtration.
- `lemma_three` is Lemma 3: a graph of Euler genus at most $`g`$ has a finite set $`S`$ such that $`G-S`$ is planar and every vertex outside $`S`$ has at most three neighbours in $`S`$.
- `plusGraph_genus`: the graph $`H^+`$ in the proof of Lemma 4 has Euler genus at most $`g`$.
- `lemma_four` is Lemma 4: a finite or countable graph of Euler genus at most $`g`$ has an acyclic colouring with $`a(g)+21`$ colours that has a closed filtration.

## Differences from the written proof

- **Lemma 2.** The written proof uses the product structure theorem for planar graphs. The Lean proof orders the vertices such that the earlier neighbours of each vertex have different colours. A count with Euler's formula finds the last vertex, and a compactness argument extends the ordering to countable graphs.
- **Lemma 3.** The written proof cites Miller's theorem that Euler genus is additive over components. The Lean proof shows the part that is needed (`genus_cut`): if a graph has Euler genus at most $`g+1`$ and the subgraph induced on $`T`$ is not planar, then the subgraph induced on the other vertices has Euler genus at most $`g`$. Lemma 3 then follows by induction on $`g`$. The intermediate claim that there are at most $`g`$ pairwise disjoint finite nonplanar subgraphs is `card_disjoint_nonplanar_le`.
- **Upper bound for a(g).** The written proof cites it. The Lean proof first shows that a finite graph with maximum degree at most $`t^3`$ has an acyclic colouring with $`6t^4`$ colours (`hasAcyclicColoring_of_degree`, a theorem of Alon, McDiarmid and Reed). It counts colourings and does not use the local lemma.

## Remarks

`product_colouring` proves the colouring of $`T\langle\kappa\rangle\boxtimes P_\infty`$ from the written proof of Lemma 2, for every number of colours: if $`\kappa`$ uses $`m`$ colours, then the product has an acyclic colouring with $`3m`$ colours that has a closed filtration. The rooted tree is given by its ancestor order. With $`m=k+1`$ this is the bound $`3(k+1)`$ in the remark on treewidth.

## Not covered

- The lower bound $`a(g)=\Omega(g^{4/7}/(\log g)^{1/7})`$ of Alon, Mohar and Sanders. The written proof quotes it and does not use it.
- The theorem that every graph of treewidth at most $`k`$ is a subgraph of some $`T\langle\kappa\rangle`$ with $`k+1`$ colours, and the product structure theorem. They are not needed for the results above.
- The quoted facts about earlier bounds: $`10g+35`$ colours, 35 colours for planar graphs, and the lower bound 5 for planar graphs.
