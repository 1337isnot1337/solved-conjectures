# Bressoud–Goulden’s conjecture

## Singleton letters, 26 December 2026

The [all-orientation bound](all-singletons.md) proves symmetric unimodality for every tournament on $`n\ge10^{100}`$ singleton letters. With an additional factor $`(1+q)^h`$, it suffices that $`n+2h\ge10^{100}`$. This lowers [Caleshu's explicit threshold](all-singletons.md#prior-bounds-and-contribution) from $`10^{900}`$. The proof uses independent random signs and a variance estimate. Its [arithmetic checks](check_all_singletons.py) also compare the signed representation with direct enumeration through order five.

The [two-vertex theorem](two-exceptions.md) proves symmetric unimodality for [issue 1263](https://github.com/1337isnot1337/solved-conjectures/issues/1263) when each letter occurs once and each strongly connected component becomes transitive on deleting at most two vertices. The exceptional vertices can have arbitrary wins and losses. The written proof uses an [integer certificate](check_two_exceptions.cpp) through order 199 and analytic estimates from order 200. The unrestricted singleton case below the explicit threshold remains open.

The [substitution theorem](blowups.md) proves the singleton assertion at every order when each strongly connected component is obtained by replacing the vertices of a tournament on at most four vertices with transitive tournaments. These examples can require arbitrarily many deletions to become transitive. A [five-vertex test](blowups.md#a-test-on-five-vertices) recognizes the class. The [finite check](check_blowups.py) uses exact coefficients through order 99.

## Major-index progress, 12 December 2026

The [effective criterion](effective.md) gives two rational inequalities on the counts that suffice for every orientation. They include arbitrary multiplicities at least 120 on at least four letters, and some profiles with a high proportion of singletons. See the [Fourier estimates](effective-fourier.md), [supporting check](check_effective.py) and [scope](effective-sources.md).

The [one-vertex theorem](apex.md) treats every singleton tournament that becomes transitive on deleting one vertex. It permits arbitrary wins and losses at that vertex and unbounded strongly connected components. See the [exact finite certificate](check_apex.py) and [audit](apex-sources.md).

The [equal-count theorem](repeated-common.md) proves symmetric unimodality at every length for every tournament when each letter present occurs the same number of times, at least twice. It extends the [earlier pairing proof](common-multiplicity.md) through the missing counts three to nine. See the [exact certificate](check_common.py) and [source record](repeated-sources.md). Singleton tournaments and unrestricted unequal counts remain open.

[The eventual theorem](eventual.md) uses Caleshu's local limits and an argument tracking a possible dip through the deletion recurrence. It gives full coefficient unimodality for all sufficiently long words, uniformly over orientations and profiles, with no effective threshold. See the [Gaussian product estimates](gaussian-products.md) and [identity checks](check_eventual.py). This is an unreviewed partial result. A finite counterexample is still possible.

[The triangle theorem](triangle.md) proves unimodality of the major-index enumerator for arbitrary multiplicities when all strongly connected components have at most three vertices. It combines earlier partial results with a symmetric decomposition and an [exact check of the remaining Gaussian shifts](check_triangle.py). The unrestricted [major-index question](https://github.com/1337isnot1337/solved-conjectures/issues/1263) remains open here. [Smara's counterexample](https://doi.org/10.5281/zenodo.24799614) settled the joint conjecture by disproving its inversion part.

## Earlier reciprocity checkpoint for [issue 350](https://github.com/1337isnot1337/solved-conjectures/issues/350)

**The unimodality conjecture is not resolved here.** We give an infinite family refuting the distinct reciprocity claim printed immediately before it, and isolate the exact tournamented-major-index factors. Do not count this as a disproof of unimodality. Priority of the reciprocity correction is not established.

The primary source is D. M. Bressoud and I. P. Goulden, [Constant term identities extending the q-Dyson theorem](https://uwaterloo.ca/math/sites/default/files/uploads/documents/bresgtams1985.pdf), *Trans. Amer. Math. Soc.* 291 (1985), 203–228, [DOI](https://doi.org/10.1090/S0002-9947-1985-0797055-8), §3 pp. 215–216. For each tournament $`T`$ and multiset word with prescribed multiplicities $`a_i`$, the tournamented inversion number counts pairs of positions in which the later letter beats the earlier. The tournamented major index sums the major indices of the two-letter subwords, a descent in such a subword occurring when its next letter beats its current letter. The source conjectures that both generating polynomials are unimodal. The statement that both are reciprocal is separate.

## Last-occurrence factors and support endpoints

Let $`\pi`$ be the order of the letters obtained by reading their last occurrences from right to left. Write $`S_j=\sum_{h=j}^n a_{\pi(h)}`$ and $`S_{n+1}=0`$, assuming positive multiplicities (discard absent letters). Theorem 3.2 of the source says that the contribution of $`\pi`$ to the tournamented-major-index polynomial is
```math
 q^{c_T(\pi)} \prod_{j=1}^n
 \begin{bmatrix} S_j-1\\ a_{\pi(j)}-1\end{bmatrix}_q,\qquad
 c_T(\pi)=\sum_{\substack{i\to j\text{ in }T\\\pi^{-1}(i)<\pi^{-1}(j)}}a_j.
```
This product form follows by rewriting the source's factor
$`(q)_N\prod_j(1-q^{a_{\pi(j)}})/(\prod_i(q)_{a_i}\prod_j(1-q^{S_j}))`$ using the usual $`q`$-factorials and telescoping.

Each Gaussian factor is a polynomial with constant and leading coefficients one. Their total degree is
```math
 \sum_{j=1}^n (a_{\pi(j)}-1) S_{j+1}
 =M-\sum_{j\lt h}a_{\pi(h)},\qquad
 M=\sum_{i\lt j}a_ia_j.
```
For each unordered pair, exactly one of $`T`$ and its arc reversal $`T^\mathrm{op}`$ contributes the later letter's multiplicity to $`c_T(\pi)+c_{T^\mathrm{op}}(\pi)`$. Thus the least and greatest exponents of the full major polynomial are
```math
 \min_\pi c_T(\pi),\qquad M-\min_\pi c_{T^\mathrm{op}}(\pi),
```
and their coefficients count the respective minimizing orders.

## An infinite nonreciprocal family

On letters $`0,1,2,3`$, take arcs
```math
 0\to3,\quad 1\to0,\quad 2\to0,\quad 2\to1,\quad 3\to1,\quad 3\to2
```
and multiplicities $`(1,1,1,m)`$ for any $`m\ge2`$. The directed triangles $`0\to3\to1\to0`$ and $`0\to3\to2\to0`$ share exactly the arc $`0\to3`$. Every total order puts at least one edge of each triangle forward. If their shared arc is forward it charges $`m\ge2`$; if it is not, two distinct forward arcs each charge at least one. The orders $`(1,2,3,0)`$ and $`(1,3,0,2)`$ both attain total charge two. Hence the minimum is two, attained by at least two permutations.

For the reversed tournament, total charge one is achieved by the order $`(3,2,1,0)`$, whose only forward arc is $`3\to0`$ of charge one. Any charge-one order has exactly one forward arc, which must be in both reversed triangles and must therefore be $`3\to0`$. The other arcs form the unique transitive order after reversing the sequence convention, so $`(3,2,1,0)`$ is the only minimizer. Thus the least nonzero coefficient of the major polynomial is at least two, while the greatest nonzero coefficient is one. This disproves reciprocity about any center, not just the claimed center.

For $`m=2`$, direct enumeration of the 60 words gives
```math
 4q^2+11q^3+16q^4+15q^5+9q^6+4q^7+q^8,
```
which is nonreciprocal but still unimodal. Reversing a word does complement the inversion statistic to $`M`$, but a two-letter major index under reversal involves the positions of the transformed adjacent descents, not the total complement $`a_i a_j-\mathop{\mathrm{maj}}`$ word by word.

As a separate structural observation, if all multiplicities equal $`m`$, Theorem 3.2 factors the whole major polynomial as
```math
 \left(\prod_{r=0}^{n-1}\begin{bmatrix}(r+1)m-1\\ m-1\end{bmatrix}_q\right)
 \,\sum_{\pi\in S_n} q^{m\,|\{i\to j:\pi^{-1}(i)<\pi^{-1}(j)\}|}.
```
The second factor is the tournament inversion enumerator at $`q^m`$ (reverse the order if using the later-beats-earlier convention). The Gaussian multiplier is reciprocal and unimodal, but does not by itself give unimodality of this product because the second factor occupies only exponents divisible by $`m`$.

