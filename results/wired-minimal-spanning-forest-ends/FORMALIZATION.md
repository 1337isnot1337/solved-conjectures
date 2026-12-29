# Lean formalization: one end in the wired minimal spanning forest

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3824) contributed the Lean formalization with Claude Opus 5.6. The written proof is by Claude and Cinna Davis.

**Status: partial.** Theorem 2 of the [proof](PROOF.md), with Lemmas 1 and 2 and the general condition of Remark 2, is proved in Lean without further hypotheses. Theorem 1 is proved from two published percolation theorems, which are explicit hypotheses.

The main module is [WiredMinimalSpanningForestEnds.lean](../../lean/Conjectures/WiredMinimalSpanningForestEnds.lean). It imports the modules named below. All names are in the namespace `WiredMinimalSpanningForestEnds`. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

Except for `SumFinite`, these are in [Basic.lean](../../lean/Conjectures/WiredMinimalSpanningForestEnds/Basic.lean). A graph is a `SimpleGraph V` on any vertex type.

- `Labels G` is the space of labellings of the edges of `G` by points of the unit interval, and `law G` is the product of the uniform measures.
- `openGraph U p` is the graph $`G[p]`$ of the edges with label at most $`p`$, and `cluster U p x` is $`K_p(x)`$.
- `ExtendedPath G x y` is a simple path from $`x`$ to $`y`$, or a pair of disjoint simple infinite paths that start at $`x`$ and at $`y`$.
- `wmsf G U` is the wired minimal spanning forest, with the definition of the text.
- `OneEnd c` says that the component `c` is infinite and contains no two-sided infinite simple path.
- `criticalValue G` is the supremum of the $`p\in[0,1]`$ for which $`G[p]`$ almost surely has no infinite component.
- `cheeger G` is the infimum of $`\lvert\partial W\rvert/\lvert W\rvert`$ over the finite nonempty sets $`W`$ of vertices. Nonamenable means that it is positive, as in the text.
- `joinedGraph U q q'` is $`D_q[q']`$. The vertices outside $`D_q`$ are kept as isolated vertices.
- `NoInfiniteClusterAtCriticality G` is assumption (A), and `ExponentialTails G` is assumption (B).
- `SumFinite G d q q' x`, in [Joining.lean](../../lean/Conjectures/WiredMinimalSpanningForestEnds/Joining.lean), is condition (1) at the vertex $`x`$. The sum starts at $`m=0`$, where the term is zero.

**Lean excerpt**

```lean
def wmsf (G : SimpleGraph V) (U : Labels G) : SimpleGraph V where
  Adj x y := ∃ h : G.Adj x y, ∀ P : ExtendedPath G x y, s(x, y) ∉ P.edges →
    ∃ f : G.edgeSet, (f : Sym2 V) ∈ P.edges ∧ U ⟨s(x, y), h⟩ < U f
```

The excerpt leaves out the proofs that the relation is symmetric and irreflexive.

"Almost surely" is `∀ᵐ U ∂law G`: the exceptional set is contained in a measurable set of measure zero. The measurability of the events themselves is not claimed. The text needs countably many edges, and this is proved for every connected locally finite graph (`countable_of_connected`).

## Theorem 2 and its lemmas

**Lean excerpt**

```lean
theorem ae_oneEnd_of_exponentialTails [Infinite V] {d : ℕ} (hc : G.Connected) (hd : DegreeLE G d)
    (hh : 0 < cheeger G) (hA : NoInfiniteClusterAtCriticality G) (hB : ExponentialTails G) :
    ∀ᵐ U ∂law G, ∀ c : (wmsf G U).ConnectedComponent, OneEnd c
```

| Written statement | Lean theorem | Module |
| --- | --- | --- |
| Almost surely all labels are different and lie in the open interval | `ae_injective`, `ae_mem_Ioo` | [OneEnd](../../lean/Conjectures/WiredMinimalSpanningForestEnds/OneEnd.lean) |
| The WMSF is a forest, for every labelling | `wmsf_isAcyclic` | [Forest](../../lean/Conjectures/WiredMinimalSpanningForestEnds/Forest.lean) |
| All its trees are infinite, almost surely | `ae_supp_infinite` | [OneEnd](../../lean/Conjectures/WiredMinimalSpanningForestEnds/OneEnd.lean) |
| Lemma 1 | `joinedGraph_finite` | [Joining](../../lean/Conjectures/WiredMinimalSpanningForestEnds/Joining.lean) |
| Lemma 2, an interval around each value | `exists_interval` | [Intervals](../../lean/Conjectures/WiredMinimalSpanningForestEnds/Intervals.lean) |
| Lemma 2, the last interval, and the critical value is less than 1 | `exists_last_interval` | [Intervals](../../lean/Conjectures/WiredMinimalSpanningForestEnds/Intervals.lean) |
| The count of connected sets that contain a vertex | `card_connected_sets_le` | [Counting](../../lean/Conjectures/WiredMinimalSpanningForestEnds/Counting.lean) |
| Steps (a) to (d), for a fixed labelling | `not_isLine` | [Lines](../../lean/Conjectures/WiredMinimalSpanningForestEnds/Lines.lean) |
| Theorem 2 | `ae_oneEnd_of_exponentialTails` | [OneEnd](../../lean/Conjectures/WiredMinimalSpanningForestEnds/OneEnd.lean) |
| Remark 2, the general condition | `ae_oneEnd_of_cover` | [OneEnd](../../lean/Conjectures/WiredMinimalSpanningForestEnds/OneEnd.lean) |
| Remark 3, last statement | `ae_finite_behind` | [Behind](../../lean/Conjectures/WiredMinimalSpanningForestEnds/Behind.lean) |

In these statements `d` is any upper bound of the degrees. The count and the second part of Lemma 2 assume $`d\ge2`$, which is no restriction for an upper bound.

Two steps differ from the text.

- In Lemma 1 the text sums over the sets $`S`$ of edges with labels in $`(q,q']`$ that join components of $`G[q]`$. The Lean proof sums over the sets of all edges inside $`W`$ with label at most $`q'`$. The factor $`(q'/q)^{d\lvert W\rvert/2}`$ is the same.
- The text quotes the bound $`(ed)^m`$ for the number of connected sets of $`m`$ vertices that contain a given vertex. The Lean proof derives it from percolation at $`p=1/d`$.

`ae_finite_behind` says: if almost surely every tree has one end, then almost surely every vertex has finitely many vertices behind it. It applies to the conclusions of both theorems. `existsUnique_ray` proves that in a locally finite tree with one end each vertex has exactly one path to infinity.

## Theorem 1

**Lean excerpt**

```lean
theorem ae_oneEnd_of_nonamenable (hH : HutchcroftTheorem.{u}) (hHH : HermonHutchcroftTheorem.{u})
    (hc : G.Connected) (hG : LocallyFinite G) (hQ : QuasiTransitive G) (hh : 0 < cheeger G) :
    ∀ᵐ U ∂law G, ∀ c : (wmsf G U).ConnectedComponent, OneEnd c

theorem ae_oneEnd_of_not_unimodular (hH : HutchcroftTheorem.{u})
    (hHH : HermonHutchcroftTheorem.{u}) (hc : G.Connected) (hG : LocallyFinite G)
    (hQ : QuasiTransitive G) (hU : ¬ Unimodular G) :
    ∀ᵐ U ∂law G, ∀ c : (wmsf G U).ConnectedComponent, OneEnd c
```

The two hypotheses are statements about all graphs in the class of the source, in the universe of `V`.

- `HutchcroftTheorem` is Theorem 1 of [Hutchcroft 2016](https://arxiv.org/abs/1605.05301): on every connected locally finite quasi-transitive graph of exponential growth, critical percolation almost surely has no infinite component.
- `HermonHutchcroftTheorem` is Theorem 4.1 of [Hermon and Hutchcroft 2021](https://arxiv.org/abs/1904.10448): on every connected locally finite nonamenable quasi-transitive graph, for every $`p\in(p_c,1)`$ and every vertex, the number of edges that touch a finite component has an exponential tail. The constant may depend on the vertex. The source also includes $`p=1`$. Its Cheeger constant divides by the sum of the degrees in $`W`$ instead of $`\lvert W\rvert`$, and for bounded degrees the two constants are positive together. `cheeger_pos_iff_volumeCheeger_pos` proves this, and `hermonHutchcroftTheorem_of_volumeCheeger` derives the hypothesis from the form with the constant of the source.

The other steps of the proof of Theorem 1 are proved.

- `exponentialTails_of_hermonHutchcroft` derives (B): it passes from edges to vertices and finds constants that do not depend on the vertex.
- `exponentialGrowth_of_cheeger_pos` in [Amenability.lean](../../lean/Conjectures/WiredMinimalSpanningForestEnds/Amenability.lean) proves that a connected graph with bounded degrees and positive Cheeger constant has exponential growth.
- `cheeger_pos_of_not_unimodular`, in the same module, proves the theorem of Soardi and Woess and of Salvatori that the text cites: a connected locally finite quasi-transitive graph whose automorphism group is not unimodular is nonamenable.

`Unimodular G` is the usual condition on stabilizers, $`\lvert\mathrm{Stab}(x)y\rvert=\lvert\mathrm{Stab}(y)x\rvert`$ for all $`x,y`$ in the same orbit. Hermon and Hutchcroft use this condition as the definition for transitive graphs. Its equivalence with the definition by Haar measure on the automorphism group is not formalized.

## What is not covered

- The theorems of Hutchcroft and of Hermon and Hutchcroft are assumed, so Theorem 1 is conditional in Lean.
- Remark 1, which describes the earlier proof for unimodular graphs, and the statement about invasion trees that Remark 3 cites from Lyons, Peres and Schramm are not formalized.
