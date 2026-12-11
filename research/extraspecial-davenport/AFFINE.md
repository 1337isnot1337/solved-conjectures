# Affine restrictions after removing a balanced triangle

Consider a list $`S`$ in the direct product of an extraspecial group of order $`3^{2s+1}`$ and exponent three with $`r`$ elementary central factors of order three. Write $`V`$ for the quotient by the commutator subgroup. It has dimension $`m=2s+r`$. Denote the projected entries by $`v_i`$ and their additive height coordinates by $`h_i`$. The commutator pairing is an alternating form on $`V`$ of rank $`2s`$. Join positions with nonzero pairing. In a balanced triangle the three pairings in cyclic order have the same nonzero value. Work over the field of three elements. Suppose there is a product-one-free list of length $`2m+3`$. Call a selection neutral when its spatial sum vanishes. By the ordering argument in [Volkmann, Theorem 1](https://arxiv.org/pdf/2611.31324v1#page=2), a nonempty neutral selection either commutes with nonzero additive height or consists of a balanced triangle and isolates with additive height zero.

## Signed fibers

For an indexed list $`D`$ of length $`d`$ put

```math
F_D(y)=\sum_{X\subseteq D,\,\sum_{i\in X}v_i=y}(-1)^{|X|}.
```

This has degree at most $`2m-d`$ in $`y`$, with negative degree meaning the zero polynomial. Indeed use the product of $`1-(\sum_{i\in D}x_i v_{ij}-y_j)^2`$ over the $`m`$ coordinates, with Boolean variables $`x_i`$. The alternating sum kills every monomial missing any variable $`x_i`$. In particular any term that survives uses at least $`d`$ degrees on the variables of the list.

Fix a balanced triple $`T`$. The list $`R`$ outside it has size $`2m`$. Thus $`F_R`$ is a constant $`c_T`$. This is the signed completion weight of $`T`$, with the signs counting only the added positions. These weights cannot all be zero. In fact their sum is one, by the critical-length argument in [Volkmann, Section 2](https://arxiv.org/pdf/2609.37262v1#page=3). Apply the negative-degree observation to the full list with the additive height included as one more coordinate. Its signed count at zero is zero. The empty contribution is one, and each other contribution has a unique triangle whose three terms reverse its sign relative to its completion.

For a subset $`D`$ of $`R`$ and a Boolean choice $`x`$ on $`T`$ let $`M_D(x)`$ count completions containing $`D`$, with signs on $`R`$ as above. Then

```math
M_D(x)=(-1)^{|D|}F_{R\setminus D}
\left(-\sum_{a\in T} x_a v_a-\sum_{i\in D}v_i\right).
```

This has degree at most $`|D|`$. In particular $`M_{\{l\}}`$ is affine.

## A transfer identity

Take a position $`l`$ outside the triple which is nonorthogonal to at least one of its three vectors. Its affine count is zero at the all-ones choice. At a choice of two corners $`j,k`$, it can be nonzero only if $`l`$ is orthogonal to both, or if it completes the pair to a balanced triangle. There is at most one such pair. Indeed, if $`l`$ has only one neighbor, the other two form the sole possible pair. With two neighbors only their pair can work. With three neighbors, two balanced replacements would require opposite orientations at their common vertex because the original triple is balanced.

Suppose a pair works, and write $`i`$ for the omitted corner. Interpolation at the all-ones point and its three neighbors gives

```math
M_{\{l\}}(x)=-c_{\{j,k,l\}}(1-x_i),
```

where for any three positions $`U`$ we set $`c_U=F_{S\setminus U}(0)`$ and $`S`$ denotes the original list. For a completion containing $`l`$ with $`i`$ omitted, the signed count on $`R`$ includes the minus sign for $`l`$. The count of completions of $`\{j,k,l\}`$ has no such sign and cannot use $`i`$. This gives the displayed minus sign.

In particular suppose $`l`$ replaces $`i`$ with nonzero weight. There is a neutral selection outside $`T`$ containing $`l`$. Its signed count equals the negative of the replacement weight. Every such selection meets the isolates of every neutral completion of $`T`$, by the [intersection property](PROFILES.md).

## Three terms cannot suffice

There is no neutral subset consisting of a noncommuting triangle alone. If such a $`T`$ exists then the outside list has no nonempty neutral subset, so $`c_T=1`$ and $`M_{\{l\}}(0)=0`$ for every outside position. For each edge $`j,k`$ the signed total over neutral subsets containing that pair is zero, since the list outside that pair has length $`2m+1`$. Each such subset contains exactly one balanced core through the pair. Hence the sum of its incident triangle weights is zero. Some replacement must have nonzero weight, contradicting the preceding identity.

## An additional restriction when the replacement meets every corner

Suppose $`l`$ is nonorthogonal to all three corners and has nonzero replacement weight. Fix any completion of $`T`$, with isolate set $`I`$. For any $`u`$ in $`I`$ nonorthogonal to $`l`$, the count $`M_{\{l,u\}}`$ is quadratic. It vanishes at every nonempty choice on $`T`$, since the three positions $`l,u`$ and a chosen corner induce two incident edges without a closing edge. So it vanishes also at the empty choice by alternating summation. Moreover no neutral selection containing $`l`$ can use two such $`u`$ because the isolates are pairwise orthogonal. Subtracting their disjoint counts shows that the neutral selections outside $`T`$ through $`l`$ avoiding all those $`u`$ still have nonzero signed count. In particular one of the isolates must be orthogonal to $`l`$.

## Consequence in the four-dimensional symplectic quotient

For symplectic rank four let the three projected corners of $`T`$ be independent, with sum $`h`$. The common orthogonal space in the nondegenerate four-dimensional quotient is the line of $`h`$. If $`l`$ meets all three corners and replaces $`i`$, its pairings with $`j,k`$ cancel, so its pairing with $`h`$ is nonzero. Every noncentral isolate is therefore prohibited in the preceding subtraction. Every neutral completion of this triple must use a central position. In particular this applies to all nonzero-weight replacements across distinct sum directions, since a replacement orthogonal to $`i`$ differs from $`i`$ by a multiple of $`h`$ in the quotient.


The conclusion concerns the completed original triangle. It does not assert that any one central position belongs to every completion. For a fixed replacement, the same signed subtraction can in fact exclude every position orthogonal to $`T`$ and nonorthogonal to $`l`$ at once in rank four. All these positions project onto the same line and commute pairwise. Thus a single neutral selection through $`l`$ outside $`T`$ meets **every** neutral completion of $`T`$ in a central position. This statement uses no bound on the number of central positions.

## Scope of the obstruction

In particular, two incident nonzero-weight triangles with independent projections onto different sum lines each have a neutral selection outside their three corners that meets all their completions centrally. For the rank-four claim, independence refers to projection onto the four-dimensional nondegenerate quotient. For the exclusion of three terms above, neutrality always includes the full radical part of the spatial quotient. A dependent projected triple may therefore still occur with isolates. A list with arbitrarily many central terms remains the main obstruction.
