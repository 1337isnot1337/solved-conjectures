# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3762) with Claude Opus 5.6.

The [Lean source](../../lean/Conjectures/GorensteinHilbertMinima.lean) proves the written results over every field: the formula for the least entry, the interval theorem, the classification in socle degrees four and five, and the sharpness test for the bound of Migliore, Nagel and Zanello. No published theorem is assumed. The parts of Macaulay's theorem that the argument needs are proved in the [supporting modules](../../lean/Conjectures/GorensteinHilbertMinima).

## Definitions

`IsStandardGorenstein 𝒜 e` describes a commutative algebra over a field $`k`$ with a grading `𝒜`. The algebra is finite-dimensional, its component of degree zero is $`k`$, and it is generated in degree one. The component of degree $`e`$ is nonzero, all later components vanish, and the socle has dimension one. The socle is the set of elements that every homogeneous element of positive degree annihilates.

`IsGorensteinHilbert k e h` says that $`h`$ is the Hilbert function of such an algebra. It is a function on all natural numbers, equal to zero above $`e`$. The algebra has its type in the same universe as $`k`$, which loses nothing because it is finite-dimensional (`IsStandardGorenstein.isGorensteinHilbert`).

`growth` is Macaulay growth on the greedy binomial expansion, and `growthFrom i j n` is $`F_{i,j}(n)`$. The functions `lowCount`, `costP`, `costQ` and `gainT` are $`b_l(s)`$, $`P(s)`$, $`Q(s)`$ and $`T(s)`$ of the [written proof](PROOF.md), and `minEntry e i j n` is the formula for the least entry. The function `gainT` truncates $`n-P(s)`$ at zero. This changes nothing in the formula, because only the $`s`$ with $`T(s)\ge s\ge1`$ matter.

## Theorems

All names are in the namespace `GorensteinHilbertMinima`. The field $`k`$ is arbitrary, and $`1\le i\lt j`$, $`2j\le e`$, $`n\ge1`$ in the first two theorems.

* `isLeast_minEntry`: the least $`h_j`$ among the Gorenstein Hilbert functions with $`h_i=n`$ is `minEntry e i j n`.
* `possible_entries`: the possible $`h_j`$ are exactly the integers from `minEntry e i j n` to $`F_{i,j}(n)`$. Neither endpoint depends on the field.
* `isGreatest_maxDrop`: the integer $`n`$ minus the least entry is the maximum in equation (1), stated with integer subtraction.
* `ncard_divisors`: $`b_l(s)`$ is the number of degree $`l`$ divisors of the first $`s`$ monomials of degree $`m`$ in colexicographic order.
* `isGorensteinHilbert_four_iff` and `isGorensteinHilbert_five_iff`: the Hilbert functions of socle degree four are the vectors $`(1,r,h_2,r,1)`$, and those of socle degree five are $`(1,r,h_2,h_2,r,1)`$, with $`r\ge1`$ and $`h_2`$ between the least entry and $`\binom{r+1}{2}`$.
* `isGorensteinHilbert_field_independent`: in socle degrees four and five, two arbitrary fields have the same Hilbert functions.

For $`e\ge4`$ and $`r\ge2`$ let $`L`$ be the bound of Migliore, Nagel and Zanello, `mnzBound e r`. It is a sum over the greedy expansion of $`r`$ in degree $`e-1`$.

* `mnzBound_le_of_isGorensteinHilbert`: $`h_2\ge L`$ over every field. This also proves the bound itself.
* `mnzBound_attained_iff`: some Gorenstein Hilbert function has $`h_1=r`$ and $`h_2=L`$ exactly when $`L=r`$, or the least $`1\le s\le r`$ with $`s-b_2(s)\ge r-L`$ exists and satisfies

```math
s+\sum_{l=0}^{e-2}b_l(s)+1+b_1(s)\le r .
```

* `isLeast_drop_one` and `testCost_four`: for a drop of one the least $`s`$ is four, and its cost is $`4e-3`$.
* `example_ten`, `example_thirteen`, `example_twentythree` and `prefix_ten`: the written examples for $`e=4`$. The bound $`9`$ for $`r=10`$ is not attained, and the bound $`12`$ for $`r=13`$ is attained. For $`r=23`$ the bound is $`19`$ and the entries $`h_2`$ are the integers from $`20`$ to $`276`$. The first ten cubics cost $`24`$ and the first nine cost $`23`$.

Migliore, Nagel and Zanello credit the example in codimension 13 to Stanley in [Example 5](https://arxiv.org/pdf/math/0609414v3#page=4). Their [note after Question 12](https://arxiv.org/pdf/math/0609414v3#page=7) credits the exclusion in codimension 10 to Boij and Zanello. The general sharpness test covers both examples.

## Scope

The [written review](AUDIT.md) credits Adrián Vázquez Velasco’s R401 for the interval in characteristic zero and in characteristic greater than the socle degree. The [archived Kiwi release v2.0.0](https://doi.org/10.5281/zenodo.25137867) identifies the collection but does not include R401. The GitHub revision cited in the review was unavailable on 28 December 2026. The Lean proof works over every field and does not import R401.

The proof follows the written argument, with explicit order ideals, functionals and a construction with exterior powers that works over the field of two elements. The written proof cites a theorem of Fortin and Reutenauer over the free skew field. In its place the module `NcRank` proves the rank statement that is needed over the division ring of left fractions of a skew polynomial ring. The comparisons with earlier work and the references to other results in this folder are not part of the formalization.
