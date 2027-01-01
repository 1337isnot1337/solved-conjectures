# Lean formalization of the answers on cellular coarse structures

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3934) with Claude Sonnet 5.6.

**Status: partial.** Lean proves parts 1 and 4 of Theorem 1 of [PROOF.md](PROOF.md) in full, which answer Problems 2.7 and 2.10, and the step of part 3 that is a theorem of ZFC. It does not formalize the consistency statements: part 2 (Problem 2.8) and the use of Laver's model in part 3 (Problem 2.9). The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/CellularCoarseStructures.lean), with the parts in [lean/Conjectures/CellularCoarseStructures](../../lean/Conjectures/CellularCoarseStructures).

## Earlier Lean proofs

Problem 2.10 for indiscrete structures already had a Lean proof without extra hypotheses: [`UnboundedCuts.proved`](https://github.com/DRMacIver/topology-by-example/blob/a3c2594ce168d7f808c1a55343069a0541da49ae/lean/TopologyByExample/OpenProblems/Resolved/UnboundedCuts.lean#L218) in David MacIver's topology-by-example, written by Codex. The proof here was written separately and reuses none of its code. It also treats inseparated structures. The earlier formalizations of Problem 2.7 that are linked from the [landing page](README.md) and found in that repository assume the continuum hypothesis.

## Main statements

All names are in the namespace `CellularCoarseStructures`.

**Lean excerpt**

```lean
theorem exists_inseparated_cellular_finitary :
    ∃ 𝓔 : CoarseStructure, Cellular 𝓔 ∧ Finitary 𝓔 ∧ LocallyFinite 𝓔 ∧ Inseparated 𝓔 ∧
      Indiscrete 𝓔

theorem isLeast_weight_indiscrete :
    IsLeast {κ | ∃ 𝓔 : CoarseStructure,
      Cellular 𝓔 ∧ LocallyFinite 𝓔 ∧ Indiscrete 𝓔 ∧ weight 𝓔 = κ} bb

theorem isLeast_weight_inseparated :
    IsLeast {κ | ∃ 𝓔 : CoarseStructure,
      Cellular 𝓔 ∧ LocallyFinite 𝓔 ∧ Inseparated 𝓔 ∧ weight 𝓔 = κ} bb

theorem exists_rapid_ultrafilter_of_large (𝓔 : CoarseStructure) (hc : Cellular 𝓔)
    (hl : LocallyFinite 𝓔) (hL : Large 𝓔) : ∃ U : Ultrafilter ℕ, IsRapid (U : Filter ℕ)
```

[Defs.lean](https://github.com/1337isnot1337/solved-conjectures/blob/main/lean/Conjectures/CellularCoarseStructures/Defs.lean) defines a `CoarseStructure` on `ℕ` as a family of entourages that covers all pairs, is closed under smaller entourages and satisfies the composition axiom. Its `weight` is the least cardinality of a base.

[Bounding.lean](https://github.com/1337isnot1337/solved-conjectures/blob/main/lean/Conjectures/CellularCoarseStructures/Bounding.lean) defines the bounding number `bb` as the least size of a family of functions from `ℕ` to `ℕ` with no common eventual upper bound.

In [Rapid.lean](https://github.com/1337isnot1337/solved-conjectures/blob/main/lean/Conjectures/CellularCoarseStructures/Rapid.lean), `IsRapid` requires the filter to contain every cofinite set. For each function from `ℕ` to `ℕ`, the filter must contain an infinite set whose increasing enumeration dominates that function pointwise.

No published theorem is assumed. The facts about $`\mathfrak b`$ and $`\mathfrak h`$ that the written proof quotes, the interval partition lemma, the lower bound of Banakh and a base tree construction are proved in Lean.

## The written proof, step by step

| PROOF.md | Lean name |
|---|---|
| Lemma 2.1 (both cases) | `exists_goodBase_of_not_dominating`, `exists_goodBase_of_dominating`, `exists_goodBase` |
| Theorem 1(4), upper bound | `exists_inseparated_weight_le_bb` |
| Theorem 1(4), lower bound | `bb_le_weight` |
| Theorem 1(3), the rapid filter | `exists_isRapid_of_large`, `exists_rapid_ultrafilter_of_large` |
| 5.1, the facts on $`\mathfrak h`$ and the sequence $`(\mathcal O_\alpha)`$ | `denseInter_of_lt_hh`, `aleph0_lt_hh`, `exists_upperBound`, `exists_hh_sequence` |
| 5.2, conditions (a)–(e) | `LevelOK` |
| Lemma 5.1 | `eq_nil_of_walk_self` |
| (5.2) | `wmap_eq` |
| 5.3, the recursion step | `exists_level`, `exists_levels` |
| Lemma 5.3 | `exists_many_branches`, the field `treats` of `LevelOK` |
| Lemma 5.4 | `orbit_card`, `finite_big_classes`, `bounded_classes` |
| Theorem 1(1) | `exists_inseparated_cellular_finitary` |

Where Lean differs from the written text:

- A link is stored as an involution `σ` of all of `ℕ` that exchanges its two ends and fixes every other point. So the map of a walk is a permutation of `ℕ`, and two walks with the same ends give the same permutation, not only maps that agree at almost all points.
- The property of Lemma 5.3 is part of the recursion step: the field `treats` records at each level that two sets which meet continuum many branches are joined by a link of that level. Lemma 5.3 then only has to show that every infinite set meets continuum many branches at all high enough levels.
- The levels are indexed by the well-ordered type `HIdx` of order type the initial ordinal of $`\mathfrak h`$.

## What is not formalized

- Theorem 1(2): the value $`\aleph_1`$ of the least weight after adding Cohen reals, and Lemma 4.1.
- In Theorem 1(3), Miller's theorem that Laver's model has no rapid ultrafilter, and hence that ZFC does not prove that a large structure exists.
