# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3715) with Claude Opus 5.6.

The Lean development proves both theorems of the [written proof](PROOF.md) and its Remarks 1, 2 and 3. It assumes no published theorem.

Source: [main module](../../lean/Conjectures/ClosenessCoarseStructures.lean), [definitions](../../lean/Conjectures/ClosenessCoarseStructures/Basic.lean), [structures from ultrafilters](../../lean/Conjectures/ClosenessCoarseStructures/Cuts.lean), [cellular structures](../../lean/Conjectures/ClosenessCoarseStructures/Cellular.lean). All names below are in the namespace `ClosenessCoarseStructures`.

## Definitions

Mathlib has no coarse structures, so the development defines them as in Section 1 of the proof. Relations are Mathlib's `SetRel`.

| Lean name | Meaning |
| --- | --- |
| `CoarseStructure X` | A family of relations on `X` that contain the diagonal. It covers all pairs and is closed under composition, inverses and smaller relations that contain the diagonal. |
| `CoarseStructure.IsFinitary` | For each entourage one integer bounds the sizes of all sets $`E(x)`$ and $`E^{-1}(x)`$. |
| `CoarseStructure.ofMetric X` | The relations that contain the diagonal and on which the distance is bounded. |
| `CoarseStructure.IsMetrizable` | The structure is `ofMetric` for some metric on `X`. |
| `CoarseStructure.HasCountableBase` | There is a countable base. |
| `CoarseStructure.IsCellular` | There is a base of equivalence relations. |
| `CoarseStructure.Close` | $`A\subseteq E[B]`$ and $`B\subseteq E[A]`$ for some entourage $`E`$. |
| `CoarseStructure.DeltaEquiv` | The two structures have the same close pairs. |
| `usual` | The structure $`\mathcal M`$ of the usual metric on the natural numbers. |
| `cuts E` | The set $`D(E)`$ of cuts that $`E`$ crosses. |
| `cutStructure p hp` | The structure $`\mathcal E_p`$ for a nonprincipal ultrafilter $`p`$. |
| `Returning p` | The property of the ultrafilter in Lemma 3. |

The proof cites the theorem that metrizable means countable base. Here it is proved for nonempty sets, as `CoarseStructure.isMetrizable_iff_hasCountableBase`.

## Theorems

| Lean name | Statement |
| --- | --- |
| `exists_nonmetrizable_deltaEquiv_usual` | Theorem 1: a finitary structure strictly smaller than $`\mathcal M`$ has the same close pairs and is not metrizable. |
| `problem_2_14` | The answer to Problem 2.14 is no. |
| `problem_2_11` | The answer to Problem 2.11 is no. |
| `metrizable_not_deltaRigid` | The answer to Question 1 of Protasov and Protasova is no, already on the natural numbers. |
| `cutStructure_not_hasCountableBase` | Lemma 2, for every nonprincipal ultrafilter. |
| `exists_nonprincipal_returning` | Lemma 3. |
| `cutStructure_deltaEquiv` | Section 4: if $`p`$ is as in Lemma 3, then $`\mathcal E_p`$ and $`\mathcal M`$ have the same close pairs. |
| `isCellular_of_deltaEquiv` | Theorem 5, for structures on an arbitrary set. |
| `no_noncellular_example` | The answer to the question behind Theorem 5 is no. |
| `mk_smaller` | There are exactly $`2^{\mathfrak c}`$ finitary structures that are strictly smaller than $`\mathcal M`$, have the same close pairs and are not metrizable. |
| `mk_finitary_deltaEquiv_usual` | Remark 1: there are exactly $`2^{\mathfrak c}`$ finitary structures with the same close pairs as $`\mathcal M`$. |
| `not_close_of_sparse` | Remark 2: if $`p`$ contains a sequence of positive integers with gaps that tend to infinity, then the sequence and its shift by one are $`\mathcal M`$-close and not $`\mathcal E_p`$-close. |
| `exists_nonprincipal_not_deltaEquiv` | Some nonprincipal ultrafilter does not work. |
| `subset_of_deltaEquiv_of_isMetrizable` | Remark 3: a metrizable coarse structure on any set contains every coarse structure with the same close pairs. |
| `eq_of_deltaEquiv_of_isMetrizable` | Remark 3: two metrizable coarse structures with the same close pairs are equal. |

**Lean excerpt**

```lean
theorem problem_2_14 : ¬ ∀ 𝓔 𝓔' : CoarseStructure ℕ, 𝓔.IsFinitary → 𝓔'.IsFinitary →
    𝓔.DeltaEquiv 𝓔' → 𝓔'.IsMetrizable → 𝓔.IsMetrizable

theorem isCellular_of_deltaEquiv {𝓔 𝓔₀ : CoarseStructure X} (hfin : 𝓔.IsFinitary)
    (hbase : 𝓔.HasCountableBase) (hsub : 𝓔₀.entourages ⊆ 𝓔.entourages) (hcell : 𝓔₀.IsCellular)
    (hδ : 𝓔₀.DeltaEquiv 𝓔) : 𝓔.IsCellular
```

## Differences from the written proof

- The upper bounds in the two counts are not in the written proof. They hold because a coarse structure is a set of subsets of a countable set. The number of ultrafilters on a countable set comes from Mathlib.
- For statement (5.1) the Lean proof does not use components of a graph. If all finite connected sets outside a finite set $`F`$ had bounded size, then an equivalence relation in $`\mathcal E`$ would contain all pairs of $`E_s`$ outside $`F`$. The points of $`F`$ can then be added one at a time.
- The Lean proof of Theorem 5 colours ordered pairs, so no order of the two points of an edge has to be chosen.

## Not covered

The earlier answer to Problem 2.11 under $`\mathfrak b=\mathfrak c`$ is not formalized. It is not used in the proofs.

The theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
