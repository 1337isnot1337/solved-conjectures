# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the original [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3952) with Claude Sonnet 5.6. During integration, OpenAI Codex and Cinna Davis added `packing_cover_spines`, which identifies exactly the spines missed by the packing, and `tuza_single_spine_slack`, which transfers the quantitative bound to graph triangles. Both assume the weighted matching lemma.

**Status: partial.** [`TuzaSpine.lean`](../../lean/Conjectures/TuzaSpine.lean) checks the packing and cover argument of the [written proof](PROOF.md) **assuming the weighted matching lemma**. The argument is conditional. Tuza’s conjecture remains open.

## The assumption

`TuzaSpine.WeightedLemma` concerns finite graphs of maximum degree at most three with no triangle component. It asks for a matching `M` and an independent set `I` satisfying

```math
3|V| \le 3|M| + \sum_{v \in I} (3 + d(v)).
```

The written proof derives this inequality from the Tutte–Berge formula and the theorems of Mantel and Brooks. The Lean theorems take the lemma as a hypothesis. The module adds no axiom.

## Checked statements

A spine belongs to at least three triples. An ordinary triple contains no spine. In the conflict graph, ordinary triples are adjacent when they share an element. For triangles the elements are graph edges.

Let `P` be the packing, `C` the cover, `U` the set of spines missed by `P`, and `p` the number of other spines. Write `b(e)` for the number of triples containing `e`. The two quantitative results give

```math
3|C| + p + \sum_{e \in U} (b(e)-3) \le 6|P|.
```

| Theorem | Statement |
| --- | --- |
| `TuzaSpine.tuza_single_spine` | Given the weighted lemma, if each triangle of a finite graph has at most one edge in at least three triangles, there are edge-disjoint triangles `P` and a set `C` of edges meeting every triangle with `#C ≤ 2 #P`. |
| `TuzaSpine.packing_cover` | Under the weighted lemma, a family of triples with at most one spine per triple and no triangle component in the conflict graph admits a packing and cover with `#C ≤ 2 #P`. |
| `TuzaSpine.packing_cover_spines` | Under the same hypotheses, the stronger inequality holds with `U` exactly the set of spines that belong to no packed triple. |
| `TuzaSpine.tuza_single_spine_slack` | Under the weighted lemma and the single-spine condition, the stronger inequality holds for graph triangles. The cover consists of graph edges and `U` consists of spines in no packed triangle. |
| `TuzaSpine.no_triangle_component` | The conflict graph of the ordinary triangles of a graph has no component which is a triangle. |

## Not formalized

- The weighted lemma.
- The unbounded examples and the comparison with other sufficient conditions.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package and `integrations/` on `main` and `research` for this statement. No formalization of it was found. The module uses Mathlib and new code only.

## Checks

The module builds with warnings as errors and passes stock-kernel replay. `lean/ProofAudit.lean` registers all five theorems above. The only axioms reported are `propext`, `Classical.choice` and `Quot.sound`. No independent review of the statements has been made.
