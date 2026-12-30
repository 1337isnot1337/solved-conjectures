# Lean formalization of the deep intersecting shadow theorems

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3902) with Claude Opus 5.6. OpenAI Codex and Cinna Davis wrote the proof.

The Lean development proves every numbered theorem of the [written proof](PROOF.md), the transfer lemma of Section 9 and the statements of Section 11. No published theorem is taken as a hypothesis. In particular the reduction of Li and Wu and the theorem of Lehman and Ron on disjoint chains are proved here. Mathlib supplies the Kruskal–Katona theorem, the Lubell–Yamamoto–Meshalkin inequalities and Hall's theorem.

[Main Lean file](../../lean/Conjectures/DeepIntersectingShadows.lean) · [Reduction and large orders](../../lean/Conjectures/DeepIntersectingShadows/LiWu.lean) · [Theorems 1 and 2](../../lean/Conjectures/DeepIntersectingShadows/FullStar.lean) · [Theorem 3](../../lean/Conjectures/DeepIntersectingShadows/Large.lean) · [Theorem 4](../../lean/Conjectures/DeepIntersectingShadows/TwoStep.lean)

## Definitions

All names are in the namespace `DeepIntersectingShadows`. Points are the elements of `Fin n`, and throughout $`n=2r+t+1`$.

* `score b G` is the number of members of `G` minus the number of `b`-sets contained in a member. `scores n r k` is the set of these integers for intersecting families of $`(r+1)`$-sets, with $`b=r+1-k`$, and `g n r k` is its largest element.
* `c t r k i` is the number $`c_i`$, defined by the binomial formula of Section 1. `few n r i B` is the family of all $`(r+1)`$-sets with at most $`i`$ points in $`B`$. The theorem `score_few` says that its score is $`c_i`$ when $`B`$ has $`t+2i`$ points, $`i\le r`$ and $`k\le r+1`$.
* `KSperner k F` says that every chain in `F` has at most `k` members. `sizes n t k` is the set of the sizes of the $`k`$-Sperner families in which $`|A\cap B|\ge t`$ for all members $`A,B`$, equal or not. By `inter_of_distinct` the case of equal members is automatic for families with at least two members.
* `family n r t k i B` is the construction on three groups of levels: the sets of size $`r+t`$ with at least $`t+i`$ points in $`B`$, all sets of sizes $`r+t+1,\ldots,r+t+k-1`$, and the sets of size $`r+t+k`$ with fewer than $`t+i`$ points in $`B`$.

## Theorems

**Formula (1).** `isGreatest_admissible` identifies `g n r k` with the largest difference between the levels $`r+t`$ and $`r+t+k`$ of an increasing $`t`$-intersecting family, for $`t\ge1`$ and $`k\le r+1`$.

**Theorem 1.** `theorem_one` assumes $`2\le k\le r`$, $`n\ge2r+3`$ and $`(t-1)(k-1)\ge2r`$ with $`t=n-2r-1`$. The largest score is
```math
\binom{n-1}{r}-\binom{n}{r+1-k},
```
and an intersecting family of $`(r+1)`$-sets attains it exactly when it is a full star.

**Theorem 2.** `theorem_two` assumes $`t\ge1`$ and $`k\le r+1`$ and proves
```math
\max_{0\le i\le r}c_i\le g\le c_0+\sum_{i=1}^{r}\max\{0,c_i-c_{i-1}\}.
```
`g_eq_of_unimodal` gives the value when the sequence is weakly unimodal.

**Theorem 3.** `theorem_three` fixes $`t\ge1`$ and $`k\ge2`$ and puts $`I=\lfloor(t-1)(k-1)/2\rfloor`$. There is a number $`R`$, depending on $`t`$ and $`k`$ only, such that for every $`r\ge R`$ the largest score is $`c_I`$. An intersecting family of $`(r+1)`$-sets attains it exactly when it consists of all $`(r+1)`$-sets with at most $`I`$ points in some set of $`t+2I`$ points.

**Theorem 4.** `theorem_four` proves $`g=\max_{0\le i\le r}c_i`$ for $`k=2`$, $`t\ge2`$, $`r\ge3`$ and $`r\ge4(t-1)`$. For $`t=k=2`$, `fullStar_optimal` says that the full stars are optimal for $`r=3,4`$, and `clique_optimal` says that the family of all $`(r+1)`$-subsets of a $`(2r+1)`$-set is optimal for every $`r\ge5`$. The auxiliary statements are `qLe_average` for inequality (14) and `qLe_transfer` for the transfer lemma (15). There `QLe t r k i z v` states that $`v`$ is an upper bound for the maximum $`Q_i(z)`$ of the written proof.

**The reduction of Li and Wu.** `li_wu` assumes $`1\le k\le r+1`$ and $`n\gt2r+1`$. The largest size of a $`k`$-Sperner family in which every union of two members has at most $`2r+1`$ points is
```math
\sum_{j=r+1-k}^{r}\binom nj+g(n,r,k).
```
`isGreatest_sizes` is the version for $`t`$-intersecting families. The steps of the proof are paired compressions (`Pairing.exists_kSperner`), the reduction to full downsets (`exists_full`), disjoint saturated chains (`exists_chains`) and the matching bound (`card_le_band`).

**Section 11.** `odd_order_maximum` fixes $`t,k\ge1`$. For all sufficiently large $`n`$ of the form $`2r+t+1`$, the largest size of a $`t`$-intersecting $`k`$-Sperner family is
```math
\sum_{j=1}^{k}\binom{n}{r+t+j}+c_I,
```
and `family n r t k I B` attains it for every set $`B`$ of $`t+2I`$ points. This includes the cases $`t=1`$ and $`k=1`$, which are proved without citing the theorems of Milner and Frankl. `index_zero_iff` says that the candidate with index zero is optimal for all large orders exactly when $`(t-1)(k-1)\le1`$. When $`(t-1)(k-1)\ge2`$, `index_zero_lt` shows that it is beaten for every $`r\ge I+k`$. For $`t\le n`$ and $`k\ge1`$, `isGreatest_distinct` shows that the maximum does not change if only distinct members are compared. The theorem `two_two` proves that the index-zero candidate is optimal for $`t=k=2`$ and every odd $`n\ge13`$.

## Scope

The results for fixed $`t,k`$ assert that a threshold exists and do not compute it. The optimal families are classified for the shadow problem in Theorems 1 and 3 only. The optimal $`t`$-intersecting $`k`$-Sperner families are not classified, and the written proof does not claim this. The general finite question of Li and Wu stays open.

The proofs of Theorems 1 to 3 follow the written argument with explicit estimates in place of the asymptotic notation. The comparison of a sparse family with its shadow uses the Kruskal–Katona theorem from Mathlib, as in the written proof. One step differs: the uniqueness in Theorem 1 comes from reversing the shifts instead of the equality case of the Erdős–Ko–Rado theorem. The proof of the reduction follows Li and Wu, except that the theorem of Lehman and Ron has its own proof by induction, with Hall's theorem.
