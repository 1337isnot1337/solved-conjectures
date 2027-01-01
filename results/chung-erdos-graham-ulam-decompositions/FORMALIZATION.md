# Lean formalization of the two decomposition maxima

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the proof in `CommonDecompositions` with Claude Opus 5.6 in [#3997](https://github.com/1337isnot1337/solved-conjectures/pull/3997).

[Main Lean file](../../lean/Conjectures/CommonDecompositions.lean) and [its submodules](../../lean/Conjectures/CommonDecompositions). The namespace is `CommonDecompositions`. The written argument is [the proof](PROOF.md).

The formalization proves the theorem of Section 1 with no assumed published result and no added axiom.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the earlier [UlamDecompositions](../../lean/Conjectures/UlamDecompositions.lean) proof with Claude Sonnet 5.6 in [#3936](https://github.com/1337isnot1337/solved-conjectures/pull/3936). This separate argument gives explicit ranges for the bounds.

- The lower bounds hold for the whole family when $`n\ge20`$, for $`k\ge3`$ graphs when $`n\ge\max(20,k)`$, and for pairs when $`n\ge4`$.
- For $`n\ge20`$, the upper bound for the whole family holds for each edge count up to $`n-3+j`$. Here $`j`$ is the largest possible number of components with an odd number of edges in a graph with $`n`$ vertices and $`n-1`$ edges.

Its main theorems are `UlamDecompositions.familyValue_mem_kGraphMinima`, `UlamDecompositions.familyValue_mem_fullFamilyMinima`, `UlamDecompositions.minimum_le_familyValue` and `UlamDecompositions.exists_pair_minimum`. The new module does not import it.

## Definitions

Graphs are Mathlib's `SimpleGraph (Fin n)`.

- `IsCommonDecomposition F r` says that there are graphs $`H_1,\ldots,H_r`$, each with at least one edge, such that every member of $`F`$ is the supremum of pairwise disjoint graphs $`P_1,\ldots,P_r`$ with `P i ≃g H i`. All graphs have the same vertex set, so each part is spanning after adding isolated vertices.
- `U F` is the least such $`r`$.
- `graphs n m` is the set of graphs on $`n`$ labelled vertices with $`m`$ edges.
- `isCommonDecomposition_U` proves that every family `F` contained in `graphs n m` admits a common decomposition with exactly `U F` pieces.
- `valuesOfSize n k` is the set of values `U F` over sets `F` of $`k`$ graphs in one `graphs n m`. Its greatest element is $`U_k(n)`$.
- `valuesOfAll n` is the set of values `U (graphs n m)` over the $`m`$ for which `graphs n m` is nonempty. Its greatest element is $`U(n)`$.
- `T n` is $`\lfloor(2n-1)/3\rfloor`$ and `Q n` is $`\lfloor(3n-1-\sqrt{n-1})/4\rfloor`$.

## The theorem

**Lean excerpt**

```lean
theorem main :
    (∃ N : ℕ, ∀ n ≥ N, IsGreatest (valuesOfSize n 2) ((2 * n - 1) / 3) ∧
      IsGreatest (valuesOfAll n) ⌊(3 * (n : ℝ) - 1 - Real.sqrt (n - 1)) / 4⌋₊) ∧
    ∀ k ≥ 3, ∃ N : ℕ, ∀ n ≥ N,
      IsGreatest (valuesOfSize n k) ⌊(3 * (n : ℝ) - 1 - Real.sqrt (n - 1)) / 4⌋₊
```

`U_two`, `U_all` and `U_of_three_le` state the three parts separately and add that the maximum is attained with $`n-1`$ edges. The thresholds $`N`$ are not computed, and small orders are not treated.

## Sections 2 to 6

- `U_star_pair`: a star and a graph with equally many edges have `U` equal to the least size of a vertex cover of the second graph.
- `sInf_coverSizes_tri` and `U_star_tri`: for the disjoint triangles with the remainder of the table in Section 2, the least cover size and the cost against the spanning star are `T n`.
- `exists_cover`: inequality (2).
- `sparse_bound`: (3) and (4), with the error $`100(r+1)^3`$ in the first estimate of (4) and $`100(r+1)^3+2`$ in the second, where $`r=\lfloor\sqrt{\lfloor\sqrt n\rfloor}\rfloor`$. The numbers $`D,M`$ of the construction appear existentially, with $`D\le M\le m`$, $`Dm\le nM+m`$, a vertex of degree at least $`D`$ in one graph and a bound $`m-M+(r+1)^2`$ on the degrees of the other.
- `matched_star` is the replacement of the decomposition in Section 4, and `matched_pair` is the pair bound for every number of edges.
- `max_cherries` is (5). Smaller numbers of two-edge paths follow by taking fewer of them.
- `oddNum_eq_oddComponents` identifies the count used in the proofs with the number of components with an odd number of edges. `oddNum_parity` and `oddNum_conditions` give the conditions (6), and `exists_of_admissible` is the converse construction.
- `isGreatest_oddComponents`: the largest odd count with $`n-1`$ edges is $`2Q+1-n`$ for $`n\ge10^6`$, which is (7). `tendsto_oddCount_div` and `tendsto_Q_div` give the limits $`1/2`$ and $`3/4`$.
- `lower_triple`, `cover_of_star` and `exists_three` are the lower bound from three graphs.
- `oddNum_le_add` and `split_small` are the upper bound up to $`n-1`$ edges.
- `split_mid` is the list (8), with its part types.

## Sections 7 to 9

- `can_matchings`: for $`E\le1000n`$ edges and degrees at most $`D`$, the common matchings of Section 7, with $`D+4001r`$ colors for any $`r\gt0`$ with $`n\le r^2`$.
- `can_block`: the update (10), under gaps with explicit constants in place of the linear margins of (9). The statement records the number of new parts, not their star types; those appear in the proof through `exists_part`.
- `exists_phase`: a run of blocks at the cost (11).
- `exists_starForest_of_card`: inequality (12).
- `can_linear`: for $`1.45n\le m\le1000n`$ at most $`(3/4-\eta)n`$ parts suffice. The written proof argues by contradiction along a subsequence. The Lean proof covers a neighborhood of each limit ratio and uses compactness.
- `can_to_thousand`: reducing to $`1000n`$ edges costs at most $`0.09n`$ parts.
- `can_large`: every edge count from $`1000n`$ on needs at most $`0.6n`$ parts.
- `can_all`: for large $`n`$, `Q n` parts suffice for every edge count.

In these statements `Can F r` allows empty parts among the $`r`$. `Can.strict` removes them.

## Section 10

- `sub_T`: for $`n=3a,3a+1,3a+2`$ the difference $`(2n-1)/3-T_n`$ is $`2/3,1/3,0`$ (the first for $`a\ge1`$).
- `not_pair_lower_estimate`: the strict estimate $`2n/3-1/3\lt U_2(n)`$ fails for the value `T n`.
- `deficit_bounds`: the two displayed bounds on $`3n/4-U(n)`$, stated for `Q n`.
- `tendsto_deficit`: $`(3n/4-Q(n))/\sqrt n\to1/4`$.
- `not_bounded_error`: no constant bounds $`\lvert Q(n)-3n/4\rvert`$.
- `consistent_estimates`: $`3n/4-\sqrt{n-1}\lt Q(n)\le 3n/4`$ for $`n\ge4`$.

Two remarks of the [review](REVIEW.md) are also proved. `U_star_le_T` says that a star and any graph with equally many edges, at most $`n-1`$, cost at most `T n` at every order. `U_of_three_le_nonisomorphic` says that the $`k\ge3`$ graphs attaining `Q n` can be chosen pairwise nonisomorphic. The computation in the review for the example in Graham's 1987 figure is not formalized.

`U_two` and `U_all` turn these statements about `T n` and `Q n` into statements about the maxima for large $`n`$.
