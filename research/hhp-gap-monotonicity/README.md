# When can one more distinct summand increase the gaps?

[Issue 1359](https://github.com/1337isnot1337/solved-conjectures/issues/1359) · 11 December 2026 · Unrefereed disproof and necessary conditions

**A counterexample.** See the [proof](COUNTEREXAMPLE.md) and [finite digit checker](verify.py). The lower order covers every sufficiently large integer. The next order misses an explicit infinite sequence. A [smaller construction](SPECTRUM.md) gives the exact cofinite orders for every starting order from 27 onward. See the [source and self-audit record](REVIEW.md). The notes below concern constraints at small orders.

Let $`A`$ be an infinite set of positive integers. Write $`S_h=h\times A`$ for the sums of exactly $`h`$ different elements and $`\Delta_h`$ for the limsup of successive gaps of $`S_h`$. [Hegyvári, Hennecart and Plagne, Conjecture 6, p. 3](https://www.cmls.polytechnique.fr/perso/plagne/Erdos-Burr.pdf#page=3) ask whether $`\Delta_{h+1}\le\Delta_h`$ always holds. A finite value $`d=\Delta_h`$ means that every interval of $`d`$ consecutive integers sufficiently far out meets $`S_h`$. In particular, gap one means cofiniteness.

## A necessary condition at every large center

**Proposition.** Suppose $`\Delta_h=d\lt\Delta_{h+1}`$. Then $`h\ge3`$. For every sufficiently large $`a\in A`$ there are an integer $`0\le r\lt d`$ and a set $`F\subset A\setminus\{a\}`$ of at most $`h-3`$ elements with the following property. For each $`E\subseteq F`$, the interval

```math
\left[2a+\sum_{e\in E}e-r,\ 2a+\sum_{e\in E}e+d-1-r\right]
```

contains no sum of $`|E|+2`$ distinct elements of $`A\setminus(F\setminus E)`$.

In particular there are at most $`h-3`$ unordered pairs of distinct elements of $`A`$ with midpoint $`a`$. At the first step beyond Proposition 7 of the source, any counterexample from three to four terms must therefore have a tail free of nonconstant three-term arithmetic progressions. More precisely, every sufficiently large doubled element lies in a block of $`d`$ missing two-term sums.

**Proof.** Choose $`L\ge1`$ such that each $`[m,m+d-1]`$ with $`m\ge L`$ meets $`S_h`$. Take an unbounded sequence of $`n`$ for which $`[n,n+d-1]`$ misses $`S_{h+1}`$. For every $`x\in A`$ with $`x\le n-L`$, a representation in $`[n-x,n-x+d-1]`$ must use $`x`$. Otherwise appending $`x`$ fills the hole. Thus

```math
2x+\sum_{b\in B_{n,x}} b=n+r_{n,x},
\qquad |B_{n,x}|=h-1,\quad
B_{n,x}\subset A\setminus\{x\},\quad 0\le r_{n,x}\lt d .
```

In particular $`x\le(n+d-1)/2`$. Fix any $`a\in A`$ with $`2a\ge L+d-1`$. Eventually $`a\le n-L`$, and every term of $`B_{n,a}`$ is at most $`n+d-1-2a\le n-L`$. The same bound of $`(n+d-1)/2`$ therefore applies to each of those terms. This second application is important because the original bound leaves a short possible tail close to $`n`$.

Pass to a subsequence with $`r_{n,a}=r`$ constant. List each $`B_{n,a}`$ in increasing order and thin the subsequence so that each coordinate is either constant or tends to infinity. Let $`F`$ consist of the constants. At least two terms tend to infinity since the sum is $`n+O_a(1)`$ and each term is at most $`(n+d-1)/2`$. Hence $`h\ge3`$ and $`|F|\le h-3`$.

If a sum as in the proposition exists, fix it once. For large indices it misses every diverging term. Appending the terms of $`F\setminus E`$ and the diverging terms now gives $`h+1`$ distinct summands in the forbidden interval. This proves the assertion. At $`E=\varnothing`$ all pairs with sum $`2a`$ must meet $`F`$, and two different such pairs are disjoint. This proves the bound.

## The three-to-four step

The endpoint geometry imposes a second necessary condition when $`h=3`$. For every sufficiently late hole, write $`M_n=\max(A\cap[1,n-L])`$. For any fixed $`a\in A`$ with $`2a\ge L+d-1`$, the two remaining terms in the proof give

```math
(n-2a+1)/2\le M_n\le(n+d-1)/2 .
```

The successor of $`M_n`$ in $`A`$ is greater than $`n-L`$. In particular, for $`A=\{a_1\lt a_2\lt\cdots\}`$ the inequality $`\Delta_4\le\Delta_3`$ holds whenever $`2a_i-a_{i+1}\to+\infty`$. This allows successive ratios tending to two.

For the unresolved case there is a coupled pair of infinite sets. Pass to a subsequence with constant parity of $`n`$. In the fixed lattice $`\mathbb Z`$ or $`\mathbb Z+1/2`$, let

```math
Y_n=\{n/2-x:x\in A,\ x\le n-L\}.
```

All its elements are at least $`-(d-1)/2`$. By a diagonal subsequence, membership at each fixed lattice point stabilizes. Denote the resulting set by $`Y`$. Write $`U\mathbin{\widehat+}U`$ for sums of two distinct members of $`U`$. Then

1. For all sufficiently large $`a\in A`$, some $`s\in Y\mathbin{\widehat+}Y`$ satisfies $`2a-d+1\le s\le 2a`$.
2. For every $`y\in Y`$, some $`t\in A\mathbin{\widehat+}A`$ satisfies $`2y\le t\le2y+d-1`$.
3. For any $`s\in Y\mathbin{\widehat+}Y`$ and $`t\in A\mathbin{\widehat+}A`$, one has $`t-s\notin[0,d-1]`$.

Indeed the two witnesses for fixed $`a`$ reflect to a pair of sum $`2a-r_{n,a}`$. Both reflected terms are bounded since their sum is bounded and they have a common lower bound. This proves the first assertion and shows $`Y`$ is infinite. Apply the witness equation at $`x=n/2-y`$ for the second. For the third, the two large terms reflected from a fixed pair in $`Y`$ are eventually distinct from a fixed pair in $`A`$. Together they would sum to $`n+t-s`$.

Every finite part of $`Y`$ also has arbitrarily far translated reflections inside $`A`$. Thus $`Y`$ has no nonconstant three-term arithmetic progression by the large-center bound. At $`d=1`$ the two restricted pair-sum sets are disjoint, although each contains all sufficiently late doubles of the opposite set.

## Scope and prior work

The [2007 article](https://doi.org/10.1017/S0963548306008224) has Proposition 7 for two to three terms and Theorems 8–9 for a subsequence. See also [Hegyvári, Conjecture 4.4](https://real-d.mtak.hu/1038/7/dc_1260_16_doktori_mu.pdf) and the [Erdős library](https://erdosproblems.ai/wiki/library/additive_bases/hegyvari_2007_answer_question_burr_erdos_restricted_addition). The [threshold estimate](../hhp-restricted-sumset-gaps/README.md) asks how soon bounded gaps first occur. [Erdős 338](https://www.erdosproblems.com/338) uses unions of arities and [Erdős 880](https://www.erdosproblems.com/880) fixes the ordinary order. None is the adjacent inequality. The [screening record](https://github.com/1337isnot1337/solved-conjectures/issues/1359) describes the sources and limits of the search.

The [counterexample](COUNTEREXAMPLE.md) settles the general question negatively for large orders. The coupled conditions are necessary only. In a construction, local equalities alone would still leave the global requirement that every sufficiently late interval meet the exact sumset.
