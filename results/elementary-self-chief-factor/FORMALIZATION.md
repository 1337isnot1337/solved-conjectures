# Lean formalization of the self-similar chief factor

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3903) with Claude Opus 5.6. Claude and Cinna Davis wrote the proof.

The formalization proves the main theorem of the [written proof](PROOF.md), Lemmas 2 to 4 and all three remarks in Section 4. It proves Lemma 1 in the cases used here. No published theorem is a hypothesis. The construction uses the wreath powers of the [formalization on simple elementary groups](../simple-elementary-groups-rank/FORMALIZATION.md), and the facts on elementary groups and their rank come from the module on [amenable non-elementary groups](../../lean/Conjectures/AmenableNonElementaryGroup.lean).

Main source: [ElementarySelfChiefFactor.lean](../../lean/Conjectures/ElementarySelfChiefFactor.lean). All names below are in the namespace `ElementarySelfChiefFactor`.

## Main statements

`exists_self_chief_factor` is the Theorem. There is a topologically characteristically simple elementary group $`P`$ with $`\xi(P)\gt\omega+1`$ that is not of semisimple type. It has a non-abelian robust chief factor $`K/L`$ and an isomorphism of topological groups from $`K/L`$ to $`P`$.

**Lean excerpt**

```lean
theorem exists_self_chief_factor :
    ∃ (P : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : IsTopologicalGroup P), Elementary P ∧
      TopCharSimple P ∧ ω + 1 < xi P ∧ ¬ SemisimpleType P ∧
      ∃ (K L : Subgroup P) (_ : L.Normal), IsChiefFactor K L ∧ NonAbelian (Factor K L) ∧ Robust K L ∧
        Nonempty (Factor K L ≃ₜ* P)
```

`question_8_25` is the answer to both parts of Question 8.25. An `InfiniteProcess` is a sequence $`G_0,G_1,\dots`$ of locally compact second countable Hausdorff groups such that $`G_0`$ is topologically characteristically simple, no $`G_n`$ is abelian, elementary of rank at most $`\omega+1`$ or of semisimple type, and $`G_{n+1}`$ is isomorphic to a robust non-abelian chief factor of $`G_n`$. The theorem gives such a sequence in which every $`G_n`$ is elementary.

**Lean excerpt**

```lean
theorem question_8_25 : ∃ S : InfiniteProcess.{0}, ∀ n, Elementary (S.G n)
```

## Definitions

The definitions of chief factors and their properties are in [ChiefFactors.lean](../../lean/Conjectures/ElementarySelfChiefFactor/ChiefFactors.lean). They follow Reid and Wesolek, [*Dense normal subgroups and chief factors in locally compact groups*](https://arxiv.org/abs/1601.07317).

* `IsChiefFactor K L` says that $`L\lt K`$ are closed normal subgroups with no closed normal subgroup strictly between them. `Factor K L` is the topological group $`K/L`$.
* `Associated` is the relation of association of two factors, given by the three equations in Section 7 of the paper.
* `QuasiDiscrete` says that the elements with open centraliser are dense.
* `Robust K L` says that no non-abelian chief factor associated with $`K/L`$ is compact or quasi-discrete.
* `IsComponent` and `SemisimpleType` are Definitions 6.10 and 6.11 of the paper.
* `StackingType` is Definition 8.19 (2) of the paper. A chief block is given by a non-abelian chief factor that represents it, and the order of the blocks is the inclusion of their centralisers. `MinCovered` says that the block is minimally covered.
* `TopCharSimple P` says that the only closed subgroups of $`P`$ that are invariant under all automorphisms of the topological group are the trivial group and $`P`$.

`Elementary` and the rank `xi` are defined in the module on amenable non-elementary groups. The theorem `SimpleElementaryGroupsRank.elementary_iff_wesolek` shows that `Elementary` is Wesolek's class.

## The lemmas and remarks

| Written proof | Lean theorem | File |
| --- | --- | --- |
| Section 1, statement (S5) | `exists_sg_mem` | [NormalSubgroups.lean](../../lean/Conjectures/ElementarySelfChiefFactor/NormalSubgroups.lean) |
| Section 2, the order of the sequences | `consIso` | [Levels.lean](../../lean/Conjectures/ElementarySelfChiefFactor/Levels.lean) |
| Formula (1) and Lemma 1, the groups | `omE`, `NA_W0`, `NA_H0` | [SelfSimilar.lean](../../lean/Conjectures/ElementarySelfChiefFactor/SelfSimilar.lean) |
| Lemma 1, the topology for $`H_0\le A`$ | `isHomeomorph_sW` | [SelfSimilarTopology.lean](../../lean/Conjectures/ElementarySelfChiefFactor/SelfSimilarTopology.lean) |
| Lemma 2 | `lemma_2` | [SelfSimilarTopology.lean](../../lean/Conjectures/ElementarySelfChiefFactor/SelfSimilarTopology.lean) |
| Lemma 3 (1) | `center_eq_bot` | [NormalSubgroups.lean](../../lean/Conjectures/ElementarySelfChiefFactor/NormalSubgroups.lean) |
| Lemma 3 (2) | `xi_le_xi_wreath` | [ElementarySelfChiefFactor.lean](../../lean/Conjectures/ElementarySelfChiefFactor.lean) |
| Formula (2) | `LL_conj` | [NormalSubgroups.lean](../../lean/Conjectures/ElementarySelfChiefFactor/NormalSubgroups.lean) |
| Section 3, the isomorphism with the local direct product | `exists_labelMap` | [Factor.lean](../../lean/Conjectures/ElementarySelfChiefFactor/Factor.lean) |
| Lemma 4 | `lemma_4` | [Factor.lean](../../lean/Conjectures/ElementarySelfChiefFactor/Factor.lean) |
| Remark 1 | `stackingType` | [Stacking.lean](../../lean/Conjectures/ElementarySelfChiefFactor/Stacking.lean) |
| Remark 2 | `remark_2` | [ElementarySelfChiefFactor.lean](../../lean/Conjectures/ElementarySelfChiefFactor.lean) |
| Remark 3 | `exists_of_admissible_any_rank`, `exists_of_admissible`, `exists_self_chief_factor_omega_pow` | [ElementarySelfChiefFactor.lean](../../lean/Conjectures/ElementarySelfChiefFactor.lean) |

The written Lemma 1 compares the two topologies on $`W`$ for every $`A\in\mathcal A`$. The Lean proof of this comparison, `isHomeomorph_sW`, assumes in addition that $`H_0\le A`$. Every group used in the construction satisfies this hypothesis, as shown by `H0_le_Θ`, `H0_le_Hn` and `H0_le_Hω`.

The proof of `exists_factor` uses `exists_labelMap` and `nonempty_quotientIso` to construct the isomorphism. The density argument for the coordinate subgroups is `eq_top_of_single_mem` in [RestrictedPower.lean](../../lean/Conjectures/ElementarySelfChiefFactor/RestrictedPower.lean).

Lemma 3 (2) is stated as $`\xi(H)\le\xi(G)`$. The bound $`\xi(H)\ge\xi(B)`$ follows from the closed embedding of $`B`$ in $`H`$ in `lemma_2`.

`remark_2` states that the rank of an elementary group is a countable ordinal, and that no infinite sequence of nontrivial elementary groups passes at each step to the discrete residual of a compactly generated open subgroup. `xi_eq_of_equiv` shows that isomorphic groups have the same rank, so the chief factor has the rank of $`P`$.

`exists_of_admissible` starts with any admissible group $`B`$ of rank greater than $`\omega+1`$. It gives a group $`P`$ as in the Theorem that is also of stacking type and contains a closed subgroup isomorphic to $`B`$. `exists_of_admissible_any_rank` has no condition on the rank of $`B`$. It gives a closed embedding of $`B`$ in a group $`P`$ of stacking type with $`\xi(B)\le\xi(P)`$, and the chief factor is robust if $`\xi(P)\gt3`$. `exists_self_chief_factor_rank` gives such a group with $`\xi(P)\ge\alpha`$ for every countable ordinal $`\alpha`$, which is stronger than the bound $`\omega^n+2`$ in Remark 3.

## Differences from the written proof

* **The first group.** The written proof takes a group of rank $`\omega+2`$ from the literature. The Lean proof takes groups of arbitrarily large countable rank from the module on amenable non-elementary groups (`AmenableNonElementaryGroup.proposition_8`), and passes to an admissible group with `SimpleElementaryGroupsRank.lemma_1`.
* **Robustness.** The written proof cites Lemma 3.14 and Proposition 7.9 of Reid and Wesolek. The file [QuasiDiscrete.lean](../../lean/Conjectures/ElementarySelfChiefFactor/QuasiDiscrete.lean) proves what is needed. If a t.d.l.c.s.c. group has a compact or quasi-discrete t.d.l.c.s.c. group as a dense normal subgroup, by an injective continuous homomorphism, then its rank is at most 3 (`rankLE_three`). So a factor of a t.d.l.c.s.c. group that is associated with a compact or quasi-discrete one has rank at most 3 (`rankLE_three_of_associated`).
* **Semisimple type.** The written proof uses Theorem 6.12 of the paper. The file [RestrictedPower.lean](../../lean/Conjectures/ElementarySelfChiefFactor/RestrictedPower.lean) shows directly that $`P`$ has no components at all (`not_isComponent`), by the argument of the written proof.
* **Stacking type.** The written remark cites Theorem 8.21 of the paper. The Lean proof is direct. It compares the centralisers of all minimally covered blocks with those of the chief factors constructed here and uses automorphisms of $`P`$ that move the coordinates and the levels.

Lemma 3.14, Proposition 7.9 and Theorems 6.12 and 8.21 of Reid and Wesolek are not formalized in general.
