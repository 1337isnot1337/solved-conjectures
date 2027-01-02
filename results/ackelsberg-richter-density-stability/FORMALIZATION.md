# Lean formalization of the density sumset stability theorem

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this partial Lean proof with Claude Opus 5.6 in [#4031](https://github.com/1337isnot1337/solved-conjectures/pull/4031).

The target is the written [stability theorem](PROOF.md), its [linear estimate](LINEAR.md) and the [finite comparison](COMPARISON.md). The Lean proof covers all three. It is **partial** in one respect: a published theorem of John T. Griesmer is an explicit hypothesis of the two stability theorems. Everything else is proved.

[Main Lean source](../../lean/Conjectures/AckelsbergRichterStability.lean) · [supporting modules](../../lean/Conjectures/AckelsbergRichterStability)

All names below are in the namespace `AckelsbergRichterStability`.

## Definitions

* `dens S M` is $`|S\cap\{1,\ldots,M\}|/M`$ for a set `S` of natural numbers.
* `HasDensity S d` states that `dens S M` tends to `d` as $`M\to\infty`$. This is ordinary natural density.
* `MeetsAll S` states that `S` meets every residue class modulo every positive integer.
* Sumsets are Mathlib's pointwise sums. Sets of positive integers are sets of natural numbers without `0`.
* `RotationPair α β A' B'` is the first form of repair. For some $`h\ge1`$, residues $`r,y`$ and an irrational $`\theta`$, the set $`A'`$ consists of the $`n\ge1`$ in class $`r`$ modulo $`h`$ whose phase $`n\theta`$ lies in a closed arc of length $`h\alpha`$. The set $`B'`$ consists of all $`n\ge1`$ outside class $`y`$ and of those in class $`y`$ whose phase lies in a closed arc of length $`h\beta-h+1`$. Both lengths are positive.
* `SparsePair h β A A' B'` is the second form. Here $`h\ge2`$, $`\beta=1-1/h`$, $`A'=A`$ lies in one class modulo $`h`$, and $`B'`$ consists of all classes but one together with one positive integer of that class.

## The two stability theorems

Both theorems fix $`\alpha,\beta\gt0`$ with $`\alpha+\beta\lt1`$ and assume `GriesmerTheorem`. Their threshold depends only on $`\alpha,\beta`$, and for `stability` also on $`\varepsilon`$. The inputs are sets $`A,B`$ of positive integers with natural densities $`\alpha,\beta`$, where $`B`$ meets every residue class, and a sequence $`N_s\to\infty`$ along which $`A+B`$ has density $`c`$.

**`stability`.** For every $`\varepsilon\gt0`$ there is $`\delta\gt0`$ such that whenever $`\alpha+\beta\le c\le\alpha+\beta+\delta`$, there are sets $`A',B'`$ and a subsequence of $`(N_s)`$ with

```math
d(A')=\alpha,\qquad d(B')=\beta,\qquad d(A'+B')=\alpha+\beta,
```

such that the symmetric differences $`A\mathbin{\triangle}A'`$ and $`B\mathbin{\triangle}B'`$ have densities at most $`\varepsilon`$ along the subsequence. The pair has one of the two forms above. This answers Question 16.7 of Ackelsberg and Richter affirmatively, given Griesmer's theorem. The corollary `question_16_7` states the answer in the form of the question, without the description of the pair.

**`linear_stability`.** There is $`\delta_0\gt0`$ such that for $`c=\alpha+\beta+\kappa`$ with $`0\le\kappa\le\delta_0`$ the same conclusion holds with linear bounds. In the rotation form both difference densities are at most $`2\kappa`$. In the sparse form the first is zero and the second is at most $`2\kappa/(1-h\alpha)`$. The theorem also states the bound with the constant of the written result: both are at most $`2\kappa/(1-h\alpha)`$ if $`\beta=1-1/h`$ for an integer $`h\ge2`$, and at most $`2\kappa`$ if there is no such integer.

## Results without the hypothesis

* `prefix_inequality`: if $`X`$ has natural density $`u\in(0,1)`$ and $`Y`$ meets every residue class, then for every $`\varepsilon\gt0`$ and all sufficiently large $`M`$ the density of $`X+Y`$ in $`\{1,\ldots,M\}`$ is at least $`u+(1-u)d_M(Y)-\varepsilon`$. No density of $`Y`$ is assumed.
* `comparison`: the finite comparison of local sumsets with cyclic sumsets, for two sets on one common scale and arbitrary auxiliary sets in the prefix. The written errors $`o(H)`$ and $`o(N)`$ appear as $`\varepsilon H`$ and $`\varepsilon N`$ with uniform constants. The sets are subsets of the natural numbers. This covers sets of integers, since the windows contain only positive integers and dropping negative elements only shrinks the actual sumset. The base scale `τ` plays the role of the lower scale: the written form follows by taking `τ` near the geometric mean of the lower scale and $`N`$. The modulus is divisible by any prescribed integer, and all auxiliary elements up to a prescribed bound are retained.
* `arith_removal`: Green's arithmetic removal lemma for $`x+y=z`$ in finite abelian groups, deduced from the triangle removal lemma in Mathlib.

Kneser's theorem for finite cyclic groups is imported from [the exact-order formalization](../../lean/Conjectures/PlagneExactOrder.lean).

## The hypothesis

`GriesmerTheorem` is Theorem 1.15 of John T. Griesmer, [*Semicontinuity of structure for small sumsets in compact abelian groups*](https://arxiv.org/abs/1807.01694), for all compact Hausdorff abelian groups with their Haar probability measure, including inner measure, near periodicity, quasi-periodic decompositions, parallel Bohr intervals and parallel cyclic progressions. The source says that exactly one of three alternatives holds. The Lean hypothesis asks for at least one, which is weaker. Only its finite cyclic case is used, through `cyclic_input`, which is the statement in Section 1 of the written proof with limits along an ultrafilter in place of subsequences.

## Differences from the written proof

* Theorems 8.7 and 9.1 of Ackelsberg and Richter are not used. The comparison above replaces them.
* Iterated subsequences are replaced by limits along an ultrafilter. The final theorems use ordinary limits and an ordinary subsequence.
* `dichotomy` states the structure of one pair before the repair. `stability` is deduced from `linear_stability`, and `question_16_7` from `stability`.

The finite illustrations in [check.py](check.py) are not premises of the proof and have no Lean counterpart. The thresholds are not explicit, as in the written result.
