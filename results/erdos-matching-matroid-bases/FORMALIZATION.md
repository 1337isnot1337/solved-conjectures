# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this Lean formalization with Claude Opus 5.6 in [#4037](https://github.com/1337isnot1337/solved-conjectures/pull/4037).

All numbered statements and examples of the four written proofs are formalized: [the matroid reduction](PROOF.md), [the endpoint comparison](ENDPOINTS.md), [the cover theorem](COVERS.md) and [the chain argument](NESTED.md). No published theorem is assumed. The packing form of Edmonds' matroid union theorem, which the written proof cites, is proved in Lean.

The root module is [MatroidBasisMatching.lean](../../lean/Conjectures/MatroidBasisMatching.lean), and every declaration below is in the namespace `MatroidBasisMatching`. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

The ground set is a finite type `V` with $`n`$ elements. Matroids are Mathlib's `Matroid V`, with rank `Matroid.eRank`.

- `basisFamily M` is the finite set of bases of `M`.
- `HasMatching G p` says that `G` has $`p`$ pairwise disjoint members. `HasRainbow` says that one member can be chosen from each of several families so that the choices are pairwise disjoint.
- `Thr r t U` is the family of $`r`$-sets with at least $`t`$ elements in the core `U`. The number of its members is `thrCount n m r t` for a core of $`m`$ elements, a sum of products of binomial coefficients.
- `F p r t n` is this count for a core of $`pt-1`$ elements. It is the written $`F_t(n)`$, and `F (c+1) r t n` is the written $`H_t(c)`$.
- `emcBound n r p` is the larger of the clique count and the star count:

```math
\max\left\{\binom{pr-1}{r},\ \binom nr-\binom{n-p+1}r\right\}.
```

- `unionThr r U t` is the union of a finite list of tests with cores `U i` and thresholds `t i`.

## Matroid reduction

Sources: [Union.lean](../../lean/Conjectures/MatroidBasisMatching/Union.lean), [Certificate.lean](../../lean/Conjectures/MatroidBasisMatching/Certificate.lean), [Crossing.lean](../../lean/Conjectures/MatroidBasisMatching/Crossing.lean).

- `exists_disjoint_bases_or_deficient`: either matroids of finite ranks $`r_i`$ on `V` have pairwise disjoint bases, or some set $`X`$ has $`\lvert V\setminus X\rvert`$ plus the sum of its ranks strictly below $`\sum_i r_i`$.
- `rainbow_certificate`: if $`n\ge\sum_i r_i-1`$ and there are no disjoint representatives, all basis families lie in threshold families with one core of size $`\sum_i t_i-1`$ and $`0\le t_i\le r_i`$.
- `feasible_realized`: every feasible tuple of thresholds is realized by matroids with exactly these basis families, and they have no disjoint representatives.
- `monotone_objective_optimum` and `monotone_objective_attained`: every coordinatewise nondecreasing objective of the basis counts has the same supremum over matroids as over feasible tuples, and a linearly ordered objective attains it at a feasible tuple.
- `ordinary_bound_iff` and `rainbow_bound_iff`: for $`p\ge2`$ and $`n\ge pr-1`$, both optima are the maximum of $`F_1(n),\ldots,F_r(n)`$.
- `single_crossing`, `exists_crossover` and `two_sizes_suffice`: the normalized difference between the star and another threshold is nondecreasing in $`n`$, and the endpoint comparison holds for all sizes exactly when it holds at the two sizes next to the crossover.
- `F_succ_le` and `F_antitone`: the counts are nonincreasing in $`t`$ when $`n\ge pr+p-2`$. `F_succ_lt` gives the strict cases and `F_symmetry` the complementary counts at $`n=pr+p-2`$.

## Endpoint theorem

Sources: [Transition.lean](../../lean/Conjectures/MatroidBasisMatching/Transition.lean), [Endpoints.lean](../../lean/Conjectures/MatroidBasisMatching/Endpoints.lean), [Ordinary.lean](../../lean/Conjectures/MatroidBasisMatching/Ordinary.lean).

- `ordinary_matroid_max`: for $`p\ge2`$, $`r\ge1`$ and $`n\ge pr-1`$, `emcBound n r p` is the maximum number of bases of a rank-$`r`$ matroid on `V` without $`p`$ disjoint bases.
- `rainbow_matroid_max`: the same number is the largest possible minimum number of bases among $`p`$ rank-$`r`$ matroids on `V` without disjoint representatives.
- `ordinary_extremal`: for $`p\ge3`$, a basis family attaining the maximum consists of all $`r`$-subsets of a fixed set of $`pr-1`$ elements or of all $`r`$-sets meeting a fixed set of $`p-1`$ elements. `ordinary_extremal_threshold` gives a maximizing threshold family for every $`p\ge2`$.
- `F_eq_emcBound_two`: for $`p=2`$ and $`n=2r`$ all thresholds tie. `F_lt_star_two` shows that the star is strictly largest for $`p=2`$ and $`n\gt2r`$.
- `F_lt_emcBound`: for $`p\ge3`$, each threshold strictly between $`1`$ and $`r`$ is strictly below the bound.
- `normD_succ_lt` and `sign_change`: let $`p\ge3`$ and $`n=pr-1+h`$ with $`1\le h\le\min(p-2,(p+1)/2)`$. The normalized consecutive difference strictly decreases in the outside count, so the signs of consecutive differences pass only from negative to positive, with at most one zero.
- `capacity_bound`: the bound holds for any family of $`r`$-sets for which a set `U` satisfies $`p\lvert B\cap U\rvert\gt\lvert U\rvert`$ for every member $`B`$.

## Cover theorem

Sources: [Additive.lean](../../lean/Conjectures/MatroidBasisMatching/Additive.lean), [Covers.lean](../../lean/Conjectures/MatroidBasisMatching/Covers.lean).

- `cover_bound`: let $`r\ge2`$ and $`n\ge(q+1)r-1`$. A family covered by finitely many tests with thresholds from $`1`$ to $`r`$ and total cost at most $`q`$ has at most `emcBound n r (q+1)` members. The cost of a test is the size of its core divided by its threshold, rounded down. The case $`q=0`$ is included. `coverBound_eq` identifies the two forms of the bound.
- `cover_no_matching`: such a family has no $`q+1`$ pairwise disjoint members.
- `cover_bound_attained`: a single test of cost $`q`$ attains the bound.
- `matroid_union_bound`: the bound holds for a union of basis families of rank-$`r`$ matroids whose matching numbers sum to at most $`q`$.
- `additive_bound_of_two_le`: let $`r\ge2`$, $`q\ge1`$ and $`n\ge(q+1)r-1`$. The sum of $`H_{t_i}(c_i)`$ with every $`t_i\ge2`$ and total cost at most $`q`$ is at most $`H_t(q)`$ for one $`t`$ from $`2`$ to $`r`$. The main case $`t_i\le r`$ is `additive_bound`. Its parts are `H_ratio_mono` for thresholds at least three, and `H_two_superadditive` and `H_two_ratio` for threshold two.

## Tests on a chain and two cores

Sources: [Rows.lean](../../lean/Conjectures/MatroidBasisMatching/Rows.lean), [Transfer.lean](../../lean/Conjectures/MatroidBasisMatching/Transfer.lean), [Chains.lean](../../lean/Conjectures/MatroidBasisMatching/Chains.lean), [TwoCores.lean](../../lean/Conjectures/MatroidBasisMatching/TwoCores.lean), [Schubert.lean](../../lean/Conjectures/MatroidBasisMatching/Schubert.lean).

- `chain_bound`: let $`p\ge2`$, $`r\ge1`$ and $`n\ge pr`$. If the cores of finitely many tests form a chain under inclusion and their union has no $`p`$ pairwise disjoint members, the union has at most `emcBound n r p` members. `chain_bound_subfamily` gives the same bound for every subfamily.
- `chain_bound_attained`: one of the two single tests named in the written theorem attains the bound. `star_test` and `clique_test` give the size of each of these tests and show that neither has $`p`$ pairwise disjoint members.
- `transfer`: the inequality for moving units between the last two tests, stated for the numbers of avoiding sets.
- `enlarged_no_matching`: let nested cores have nondecreasing thresholds $`t_i\ge1`$ and counts $`a_i`$ with sum less than $`p`$, and put $`S_i=\sum_{j\le i}a_jt_j`$. If the $`i`$-th core has at most $`S_i+t_i-1`$ elements for each $`i`$, the union of the tests has no $`p`$ pairwise disjoint members.
- `two_core_bound`: the same bound for the union of two tests with arbitrary cores.
- `chain_cover_two`: for $`p=2`$, a union of tests on a chain without two disjoint members lies in one test of cost one.
- `exists_schubert_matroid` and `not_dominates_iff`: on `Fin n`, the $`r`$-sets whose increasing enumeration dominates a strictly increasing sequence are the bases of a matroid, and the other $`r`$-sets form a union of tests on initial segments.
- `schubert_nonbases_bound`: the bound for the $`r`$-element nonbases of such a matroid when they contain no $`p`$ pairwise disjoint sets.
- `tests_eq_schubert_nonbases`: conversely, if $`n\ge pr`$, a union of tests on initial segments without $`p`$ disjoint members is the family of nonbases for one sequence.

## Examples

Source: [Examples.lean](../../lean/Conjectures/MatroidBasisMatching/Examples.lean).

- `two_blocks`: the triples inside either of two disjoint five-element sets have a cover of total cost two, and no single test of cost at most two covers them.
- `nine_chain`, `nine_core_sizes`, `nine_no_single_cover` and `nine_no_pair_cover`: the nine-vertex family is a union of two tests on a chain without three disjoint members. No test of cost at most two covers it, and no two tests of cost at most one cover it.
- `six_intersecting`, `six_shifted`, `six_no_cover` and `six_no_chain_cover`: the six-vertex family is shifted and has no two disjoint members. It has no cover of total cost at most one, and no union of tests on a chain without two disjoint members contains it.

## Scope

The results concern matroid basis families, covers by tests and unions of tests on a chain or with two cores. The Erdős Matching Conjecture for arbitrary uniform families is not proved here. The results of other authors quoted on the [landing page](README.md) and the finite Python checks are not formalized.
