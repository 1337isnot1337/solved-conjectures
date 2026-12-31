# Lean formalization

[`TuzaSpine.lean`](../../lean/Conjectures/TuzaSpine.lean) checks the packing and cover argument of the [written proof](PROOF.md), **assuming its weighted matching lemma**. The lemma itself is not formalized, so this is a conditional and partial formalization. Tuza's conjecture remains open.

## The assumption

`TuzaSpine.WeightedLemma` is the written weighted lemma: a finite graph of maximum degree at most three, no component of which is a triangle, has a matching `M` and an independent set `I` with `|V| - |M| ≤ ∑ (1 + d(v)/3)` over `v ∈ I`. The written proof derives it from the Tutte–Berge formula, Mantel's theorem and Brooks's theorem. It is a hypothesis of the main theorems, not an axiom.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `TuzaSpine.tuza_single_spine` | Given the weighted lemma, if each triangle of a finite graph has at most one edge in at least three triangles, there are edge-disjoint triangles `P` and a set `C` of edges meeting every triangle with `#C ≤ 2 #P`. |
| `TuzaSpine.packing_cover` | The same for a family of triples with at most one spine each, whose conflict graph has no triangle component, together with the slack term of the written estimate. |
| `TuzaSpine.no_triangle_component` | The conflict graph of the ordinary triangles of a graph has no component which is a triangle. |

## Not formalized

- The weighted lemma.
- The unbounded examples and the comparison with other sufficient conditions.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package and `integrations/` on `main` and `research` for this statement. No formalization of it was found. The module uses Mathlib and new code only.

## Checks

The module builds with warnings as errors, and `scripts/verify_lean_target.py` passes on the three theorems above: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3952) with Claude.
