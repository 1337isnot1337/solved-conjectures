# Lean formalization of the counterexamples to Wesolek’s questions

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3898) with Claude Opus 5.6. Claude and Cinna Davis wrote the proof.

The module [`AmenableNonElementaryGroup`](../../lean/Conjectures/AmenableNonElementaryGroup.lean) proves the ten numbered results in the [written proof](PROOF.md), from Theorem 1 through Lemma 10. It has no hypotheses for published theorems and uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. All names below are in the namespace `AmenableNonElementaryGroup`.

## Definitions

- `TDLC G` and `TDLCSC G`: the topological group `G` is Hausdorff, totally disconnected and locally compact, and in the second case also second countable. `CG G`: some compact subset generates `G`.
- `Elementary G` is Wesolek's class $`\mathcal E`$. It is the smallest class of t.d.l.c.s.c. groups that contains the profinite and the discrete ones and is closed under extensions, closed subgroups, Hausdorff quotients and directed unions of open subgroups.
- `Amenable G`: there is a left-invariant mean on the bounded continuous real functions on `G`.
- `ProP p G`: `G` is compact and its quotients by open normal subgroups are `p`-groups.
- `Res G` is the intersection of all open normal subgroups. `RankLE α G` says that the decomposition rank of `G` is at most the ordinal `α`, and `xi G` is the rank $`\xi(G)`$. For a group without a rank, `xi G` is 0. The theorems (R1) and (R2) assume that the group has a rank (`Ranked G`).
- `AE L` is the class $`\mathcal{AE}`$. It is the smallest class of locally compact Hausdorff groups that contains the compact groups and the discrete amenable groups and is closed under closed subgroups, Hausdorff quotients, directed unions of open subgroups and extensions.
- `ClassA G`: `G` is a t.d.l.c.s.c. group that is elementary and amenable. This is the class $`\mathcal A`$.
- `ClassS S`: `S` is a non-discrete, compactly generated, topologically simple t.d.l.c. group. This is the class $`\mathcal S`$.
- `Problem92`: every non-elementary t.d.l.c.s.c. group $`G`$ has closed subgroups $`K\trianglelefteq H`$ with $`H/K\in\mathcal S`$.

## Main results

**Lean excerpt**

```lean
theorem theorem_1 (p : ℕ) [Fact p.Prime] :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : TDLCSC G), CG G ∧ Amenable G ∧
      (∃ V : Subgroup G, IsOpen (V : Set G) ∧ IsCompact (V : Set G) ∧ ProP p V) ∧
        ¬ Elementary G

theorem proposition_2 (G : Type u) [Group G] [TopologicalSpace G] [TDLCSC G] (h : AE G) :
    Elementary G

theorem corollary_3 :
    ¬ Problem92 ∨ ∀ p : ℕ, p.Prime → ∃ (S : Type) (_ : Group S) (_ : TopologicalSpace S)
      (_ : IsTopologicalGroup S), ClassS S ∧ Amenable S ∧
        ∃ V : Subgroup S, IsOpen (V : Set S) ∧ IsCompact (V : Set S) ∧ ProP p V
```

`theorem_1` says that for every prime $`p`$ there is a compactly generated amenable t.d.l.c.s.c. group that has a pro-$`p`$ compact open subgroup and is not elementary. `problem_9_6_negative` states the negative answer to Problem 9.6 of Caprace and Monod, and `kourovka_19_107_negative` states the negative answer to Problem 19.107 of the Kourovka Notebook.

These statements are about groups in `Type`. `theorem_1_universe`, `problem_9_6_negative_universe` and `kourovka_19_107_negative_universe` give the same results in every universe, and `proposition_2` holds in every universe.

## Other statements

| Written proof | Lean | File |
| --- | --- | --- |
| (R1) | `xi_eq_iSup_add_one`, `xi_res_lt` | [Elementary](../../lean/Conjectures/AmenableNonElementaryGroup/Elementary.lean) |
| (R2) | `xi_le_of_injective`, `xi_le_of_quotient` | [Elementary](../../lean/Conjectures/AmenableNonElementaryGroup/Elementary.lean) |
| (E1) | `Elementary.of_injective` | [Elementary](../../lean/Conjectures/AmenableNonElementaryGroup/Elementary.lean) |
| (E2) | `Elementary.of_denseNormal` | [DenseNormal](../../lean/Conjectures/AmenableNonElementaryGroup/DenseNormal.lean) |
| Fact 4 | `fact_4` | [Glue](../../lean/Conjectures/AmenableNonElementaryGroup/Glue.lean) |
| (S1), (S2), (S3) | `SplitInclusion.mem_normalizer`, `SplitInclusion.not_normal`, `SplitInclusion.comp` | [Glue](../../lean/Conjectures/AmenableNonElementaryGroup/Glue.lean) |
| Lemma 5 | `lemma_5` | [Completion](../../lean/Conjectures/AmenableNonElementaryGroup/Completion.lean) |
| Lemma 6 | `lemma_6` | [TreeRank](../../lean/Conjectures/AmenableNonElementaryGroup/TreeRank.lean) |
| Lemma 7 | `lemma_7` | [CompactGeneration](../../lean/Conjectures/AmenableNonElementaryGroup/CompactGeneration.lean) |
| Proposition 8 | `proposition_8` | [LargeRank](../../lean/Conjectures/AmenableNonElementaryGroup/LargeRank.lean) |
| Lemma 9, Lemma 10 | `lemma_9`, `lemma_10` | [BorelSets](../../lean/Conjectures/AmenableNonElementaryGroup/BorelSets.lean) |
| Kunen–Martin theorem | `kunen_martin` | [KunenMartin](../../lean/Conjectures/AmenableNonElementaryGroup/KunenMartin.lean) |
| Theorem 1 | `theorem_1` | [Boundedness](../../lean/Conjectures/AmenableNonElementaryGroup/Boundedness.lean) |
| Proposition 2 | `proposition_2` | [ClassAE](../../lean/Conjectures/AmenableNonElementaryGroup/ClassAE.lean) |

The decomposition rank is defined by recursion on ordinals from (R1). `elementary_iff_ranked` proves that a t.d.l.c.s.c. group is elementary if and only if it has a rank, and `xi_lt_omega_one` proves that the rank is a countable ordinal.

`lemma_9` says that the set $`\mathcal M`$ is Borel in the space of all closed subgroups of $`\mathrm{Sym}(\mathbb N)`$ with the Effros Borel structure. `lemma_10` holds for every Polish topology that generates this Borel structure.

## Differences from the written proof

The identity (T1) in the written proof requires trivial labels at the vertex $`v`$ and its descendants. The lemma [`conj_single`](../../lean/Conjectures/AmenableNonElementaryGroup/TreeGroup.lean#L340) assumes trivial labels at $`v`$ and at every vertex of smaller height. This stronger hypothesis holds wherever the Lean proof uses the identity.

- Lemma 10: the Lean proof projects along the closed subgroup $`O`$ and not along finite tuples of generators. It describes compact generation of $`O`$ and the inclusion $`M'\le\mathrm{Res}(O)`$ by paths in countable graphs on finite tuples of natural numbers.
- Proposition 2: the Lean proof uses neither the Kakutani–Kodaira theorem nor the Gleason–Yamabe theorem. It shows by induction on $`\mathcal{AE}`$ that every σ-compact locally compact group with an injective continuous homomorphism to a group in $`\mathcal{AE}`$ has only elementary t.d.l.c.s.c. quotients. For compact groups this needs two facts that are proved in the module. The finite-dimensional representations of a compact group separate its points (`exists_rep`), and a totally disconnected quotient of a locally compact group with a faithful finite-dimensional representation is discrete (`discrete_of_linear`).

The remarks in Section 9 of the written proof are not formalized. `theorem_1` is a pure existence statement, as in the written proof.
