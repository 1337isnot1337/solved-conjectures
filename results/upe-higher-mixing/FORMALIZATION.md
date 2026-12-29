# Lean formalization

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3833) contributed the Lean formalization with Claude Opus 5.6. The written proof is by Claude and Cinna Davis.

The theorem of the [written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/upe-higher-mixing/PROOF.md) is proved in Lean 4 with Mathlib, for every $`k\ge2`$ and without unproved hypotheses. The sources are

- [the main module](../../lean/Conjectures/UpeHigherMixing.lean) with Sections 4 to 6 for the subshift and the final theorems,
- [entropy of covers and UPE](../../lean/Conjectures/UpeHigherMixing/Entropy.lean),
- [block subshifts](../../lean/Conjectures/UpeHigherMixing/Blocks.lean),
- [columns and the forbidden pattern](../../lean/Conjectures/UpeHigherMixing/Columns.lean),
- [the construction of the levels](../../lean/Conjectures/UpeHigherMixing/Construction.lean).

The definitions of independence sets and IE-tuples, the shift action on a subshift and Lemma 2 come from the [module on independent pairs](../../lean/Conjectures/IndependentPairsMinimal/Defs.lean) and [its main file](../../lean/Conjectures/IndependentPairsMinimal.lean). All other names below are in the namespace `UpeHigherMixing`. The proofs depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Main theorem

**Lean excerpt**

```lean
theorem exists_minimal_subshift (k : ℕ) (hk : 2 ≤ k) :
    ∃ (X : Subshift (Fin (k + 1)) ℤ) (a : ℕ → ℕ),
      AddAction.IsMinimal ℤ X.carrier ∧
      (∀ x : X.carrier, Dense (Set.range fun n : ℕ => (n : ℤ) +ᵥ x)) ∧
      StrictMono a ∧ (∀ n, 1 ≤ a n) ∧
      (∀ j, IsOpen (cylinder X j) ∧ (cylinder X j).Nonempty) ∧
      (∀ x : Fin k → X.carrier, IsIETuple ℤ x) ∧
      HasUPE (fun x : X.carrier => (1 : ℤ) +ᵥ x) k ∧
      (∀ n, ⋂ i : Fin (k + 1), {x : X.carrier | ((i * a n : ℕ) : ℤ) +ᵥ x ∈ cylinder X i} = ∅) ∧
      ¬ HasPositiveIndependenceDensity ℤ (cylinder X) ∧
      ¬ HasUPE (fun x : X.carrier => (1 : ℤ) +ᵥ x) (k + 1)
```

For every $`k\ge2`$ there are a minimal subshift $`X`$ on the letters $`0,\dots,k`$ and integers $`1\le a_0\lt a_1\lt\cdots`$ such that

1. every tuple in $`X^k`$ is an IE-tuple, and $`X`$ has UPE of order $`k`$,
2. for every $`n`$ no point has the letters $`0,1,\dots,k`$ at the places $`0,a_n,\dots,ka_n`$,
3. $`([0],\dots,[k])`$ does not have positive independence density, and $`X`$ does not have UPE of order $`k+1`$.

The cylinders $`[j]`$ are open and nonempty. Every forward orbit is dense, which is the definition of minimality used by Zhang and Zhou.

## Consequences

- `problem_7_4_false` negates the statement asked for in Problem 7.4 of [Zhang and Zhou](https://arxiv.org/abs/2611.24665). It holds already for homeomorphisms of compact metrizable spaces.
- `exists_minimal_hasUPE_not_succ` says that for every $`k\ge2`$ there is a minimal homeomorphism of a compact metrizable space that has UPE of order $`k`$ and not of order $`k+1`$.
- `exists_minimal_hasUPE_iff_le` sharpens this: such a system can be chosen to have UPE of order $`r`$ exactly for $`1\le r\le k`$. It uses `HasUPE.mono`, that UPE of one order implies UPE of all smaller orders.
- `not_isIETuple_of_mem_cylinder` is the last sentence of the proof: if $`([0],\dots,[k])`$ does not have positive independence density, as in the example, then a tuple with one point in each of $`[0],\dots,[k]`$ is not an IE-tuple.

## Definitions

- `Subshift` is Mathlib's type of closed shift-invariant sets of sequences, and `AddAction.IsMinimal` says that every orbit is dense. The action is $`(n\cdot x)_m=x_{n+m}`$, so the map $`\sigma`$ is the action of $`1`$.
- `IsIndependenceSet`, `HasPositiveIndependenceDensity` and `IsIETuple` are the definitions of Section 1 of the written proof, for actions of any additive group.
- `coverEntropy T V` is the topological entropy of the cover $`V`$. It is the upper limit of $`\tfrac1n\log N_n`$, where $`N_n`$ (`coverCount`) is the least number of members of the $`n`$-fold join that cover the space. `tendsto_coverEntropy` proves that this is a limit for finite covers. `coverEntropy_id` checks that finite covers have entropy 0 for the identity map.
- `HasUPE T r` says that every cover by $`r`$ open sets, none of them dense, has positive entropy. `IsEntropyTuple` is the definition of entropy tuples in [Kerr and Li](https://arxiv.org/abs/math/0603585), Section 3. `hasUPE_iff_isEntropyTuple` proves for compact Hausdorff spaces and $`r\ge1`$ that UPE of order $`r`$ holds if and only if every $`r`$-tuple whose entries are not all equal is an entropy tuple.

## The steps of the written proof

- **Lemma 1:** `BlockSystem.exists_window_eq`, `BlockSystem.isMinimal` and `BlockSystem.dense_forward_orbit`, for all block systems over a discrete alphabet.
- **Lemma 2:** `exists_independenceSet_of_intervals`, with the constant $`d`$. The proof of part 1 uses the version `IndependentPairsMinimal.hasPositiveIndependenceDensity_of_intervals`, whose conclusion does not display the constant.
- **Section 3:** `Level` with the properties (P) and (Q), `exists_next` for the step and `exists_tower` for the whole sequence. The Lean index $`n`$ of a level is the index $`n+1`$ of the text.
- **Proposition 3:** the field `IsNext.noPattern`, proved in `exists_next`, for finite concatenations, and `Tower.not_pattern` for the points of the subshift.
- **Section 5:** `Tower.exists_free_places` is the claim with the lower bound for the set of places, and `Tower.isIETuple` is part 1.
- **Section 6:** `Tower.coverCount_le_types` is the count, and `Tower.coverEntropy_cylinder` says that the cover by the complements of $`[0],\dots,[k]`$ has entropy $`0`$.

## Differences from the written proof

The written proof translates IE-tuples into entropy tuples by Theorem 3.16 of Kerr and Li. The formalization does not use this theorem and does not prove it in general. It proves the elementary direction, from independence to positive entropy (`hasUPE_of_isIETuple`), which gives UPE of order $`k`$. For order $`k+1`$ the count of Section 6 bounds the number of names of the cover directly, so the entropy is $`0`$, and the lack of positive independence density follows from the elementary direction.

The proof of Proposition 3 cuts the words at the long stretches $`b^D`$ and $`c_\tau^D`$ and treats the pieces separately, where the text distinguishes cases for the position of the pattern. The bound (2) is replaced by an induction for the number of types.

The remark that the example is topologically mixing, which the text takes from Theorem 1.1 of Zhang and Zhou, is not formalized.
