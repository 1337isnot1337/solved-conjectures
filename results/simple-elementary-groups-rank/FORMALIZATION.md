# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3901) with Claude Opus 5.6. Claude and Cinna Davis wrote the proof.

The module [`SimpleElementaryGroupsRank`](../../lean/Conjectures/SimpleElementaryGroupsRank.lean) proves the numbered lemmas, proposition and theorems of the [written proof](PROOF.md). It also proves the rank bounds in Remark 1 and the assertion about compact generation in Remark 2. The proofs use only `propext`, `Classical.choice` and `Quot.sound`. All names below are in the namespace `SimpleElementaryGroupsRank`, unless another one is given. The basic theory of elementary groups and of the rank comes from the module [`AmenableNonElementaryGroup`](../../lean/Conjectures/AmenableNonElementaryGroup.lean).

## Definitions

- `Elementary G` is Wesolek's class $`\mathcal E`$ in the form with all closure properties: extensions, closed subgroups, Hausdorff quotients and directed unions of open subgroups. `WesolekElementary G` is the smaller list of closure properties in Section 1 of the written proof. `elementary_iff_wesolek` proves that both define the same class.
- `xi G` is the decomposition rank $`\xi(G)`$, an ordinal. For a group without a rank `xi G` is 0. The elementary groups are exactly the t.d.l.c.s.c. groups with a rank (`AmenableNonElementaryGroup.elementary_iff_ranked`).
- `TopologicallySimple S`: `S` is nontrivial and its only closed normal subgroups are the trivial one and `S`.
- `TopCharSimple G`: every closed subgroup of `G` that is invariant under all automorphisms of the topological group is trivial or `G`.
- `TopPerfect G`: the commutator subgroup of `G` is dense. `Admissible H` is the notion of an admissible group in Section 1.
- `NN Λ D` is the group $`N`$ of Section 3 for a linearly ordered set `Λ`. The data `D : Base H` consist of the set $`Z`$ with its action of $`H`$, the point $`o`$ and the subgroup $`U`$. `Om Λ D` is $`\Omega`$, `Idx Λ D` is $`I`$, and `NN.sg i h` is $`h^{[i]}`$.
- `thompsonF` is Thompson's group $`F`$, as a group of order automorphisms of $`\mathbb R`$ that are the identity outside $`(0,1)`$. `thompsonQ` is its commutator subgroup $`Q`$, and `Dy01` is the set $`\Lambda`$ of the dyadic rationals between 0 and 1.
- `HH D τ` is the group $`H'=N\rtimes Q`$, where the homomorphism `τ` describes the action of $`Q`$ on $`\Lambda`$.

## Main results

**Lean excerpt**

```lean
theorem theorem_1 {G : Type u} [Group G] [TopologicalSpace G] (hG : Elementary G) :
    ∃ (S : Type u) (_ : Group S) (_ : TopologicalSpace S) (C : Subgroup S) (q : C →* G),
      Elementary S ∧ TopologicallySimple S ∧ IsClosed (C : Set S) ∧ IsOpenQuotientMap q ∧
        xi G ≤ xi S

theorem theorem_2 : ∃ (S : Type) (_ : Group S) (_ : TopologicalSpace S),
    Elementary S ∧ TopologicallySimple S ∧ ω + 1 ≤ xi S

theorem problem_9_3_negative :
    ¬ ∀ (S : Type) [Group S] [TopologicalSpace S], Elementary S → TopologicallySimple S → xi S = 2

theorem exists_simple_rank_ge (α : Ordinal.{0}) (hα : α < ω₁) :
    ∃ (S : Type) (_ : Group S) (_ : TopologicalSpace S),
      Elementary S ∧ TopologicallySimple S ∧ α ≤ xi S
```

`theorem_1` says that every elementary group $`G`$ is the image of a closed subgroup $`C`$ of a topologically simple elementary group $`S`$ under a continuous open homomorphism, and that $`\xi(G)\le\xi(S)`$. `theorem_2` gives a topologically simple elementary group of rank at least $`\omega+1`$. `problem_9_3_negative` is the negative answer to the question of Caprace and Monod whether all topologically simple elementary groups have rank 2.

`exists_simple_rank_ge` says that topologically simple elementary groups have arbitrarily large countable rank. `exists_simple_rank_gt_omega_pow` is the bound $`\xi(S)\gt\omega^n+2`$ of Remark 1.

## Other statements

| Written proof | Lean | File |
| --- | --- | --- |
| The class $`\mathcal E`$ and (E1) | `elementary_iff_wesolek` | [Definition](../../lean/Conjectures/SimpleElementaryGroupsRank/Definition.lean) |
| (E3) | `fact_E3` | [RankTwo](../../lean/Conjectures/SimpleElementaryGroupsRank/RankTwo.lean) |
| (E4) | `fact_E4` | [RankTwo](../../lean/Conjectures/SimpleElementaryGroupsRank/RankTwo.lean) |
| Rank of $`(\mathbb Z/2)^{\mathbb Z}\rtimes\mathbb Z`$ is at least 3 | `elementary_lamp`, `three_le_xi_lamp` | [RankTwo](../../lean/Conjectures/SimpleElementaryGroupsRank/RankTwo.lean) |
| Lemma 1 | `lemma_1` | [Start](../../lean/Conjectures/SimpleElementaryGroupsRank/Start.lean) |
| Lemma 2, formula (1) | `NN.mul_apply`, `NN.inv_apply`, `NN.smul_mem_cone` | [Wreath](../../lean/Conjectures/SimpleElementaryGroupsRank/Wreath.lean) |
| Formulas (2) and (3) | `NN.mem_cone_iff`, `NN.conj_apply` | [Wreath](../../lean/Conjectures/SimpleElementaryGroupsRank/Wreath.lean) |
| Topology of $`N`$ | `NN.isOpenEmbedding_kap`, `NN.topology_unique` | [WreathTopology](../../lean/Conjectures/SimpleElementaryGroupsRank/WreathTopology.lean) |
| Lemma 3 | `NN.lemma_3` | [WreathTopology](../../lean/Conjectures/SimpleElementaryGroupsRank/WreathTopology.lean) |
| Lemma 4 (1) | the `IsPretransitive` instance and `NN.exists_smul_idx` | [Wreath](../../lean/Conjectures/SimpleElementaryGroupsRank/Wreath.lean) |
| Lemma 4 (2) | `NN.dense_iSup_sg` | [WreathTopology](../../lean/Conjectures/SimpleElementaryGroupsRank/WreathTopology.lean) |
| Facts on Thompson's group | the `IsPerfect` and `Countable` instances, `thompsonQ_transitive`, `dyAct_injective` | [ThompsonPerfect](../../lean/Conjectures/SimpleElementaryGroupsRank/ThompsonPerfect.lean) |
| Proposition 5 | `proposition_5_1`, `proposition_5_2`, `proposition_5_3` | [Extension](../../lean/Conjectures/SimpleElementaryGroupsRank/Extension.lean) |
| Section 4 | `Tower.exists_simple` | [Limit](../../lean/Conjectures/SimpleElementaryGroupsRank/Limit.lean) |
| Theorem 1 | `theorem_1` | [Theorem](../../lean/Conjectures/SimpleElementaryGroupsRank/Theorem.lean) |
| Remark 2 | `discrete_of_cg`, `not_cg_of_two_lt`, and `exists_simple_not_cg` in the main module | [RankTwo](../../lean/Conjectures/SimpleElementaryGroupsRank/RankTwo.lean) |

(E2) is `AmenableNonElementaryGroup.xi_le_of_injective` and `AmenableNonElementaryGroup.xi_le_of_quotient`.

`proposition_5_1`, `proposition_5_2` and `proposition_5_3` hold for every nonempty countable linearly ordered set `Λ` and every countable discrete group with an action on `Λ` that has the properties used in the proof. `proposition_5_2` also assumes that `Λ` has no least element. `exists_step` applies them to Thompson's group.

## Differences from the written proof

- Thompson's group: the written proof cites the facts on $`Q`$. The Lean proof uses that $`Q`$ is countable and perfect, preserves the order and acts faithfully and transitively on $`\Lambda`$. These facts are proved. `Q` is also shown to be infinite and to consist of elements that are the identity near 0 and near 1 (`thompsonQ_le_thompsonC`). That $`Q`$ is simple and contains all such elements of $`F`$ is not needed and not formalized.
- The union $`S`$ of the groups $`S_n`$ is a subgroup of the group of germs of sequences. In Lean the first group of the tower has the index 0.
- (E4): the rank is computed with an increasing sequence of compactly generated open subgroups $`O_i`$. If the supremum of the ranks of the groups $`\mathrm{Res}(O_i)`$ is a successor ordinal, then the union of these groups is trivial or dense, and the rank is 2.
- Remark 1: the written proof cites e Silva for groups of rank $`\omega^n+2`$. The Lean proof uses `AmenableNonElementaryGroup.proposition_8`, which gives elementary groups of arbitrarily large countable rank.

## What is not covered

The Lean module does not define quasi-products or state the classification of Reid and Wesolek, so the sentence of Remark 1 on case (6) of their Theorem 8.21 is covered only through the existence of topologically simple elementary groups of rank greater than $`\omega+1`$. The existence of elementary groups of rank exactly $`\omega^n+2`$, which Remark 1 cites from e Silva, is not proved. Only the bounds in `exists_simple_rank_ge` and `exists_simple_rank_gt_omega_pow` are. Remarks 3 and 4 are comments without a formal statement. Like the written proof, the module gives no characterisation of the topologically simple elementary groups.
