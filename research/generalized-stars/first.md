# Generalized stars with an arbitrary first degree

**Partial answer to [#1893](https://github.com/1337isnot1337/solved-conjectures/issues/1893).** For [Question 6.4 of Bucić, Draganić, Sudakov and Tran](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=28), we determine the order of the Turán number when the last branching degree is maximal among the degrees **after the first**. Allowing a larger first degree introduces a second family of terms. In every uniformity from seven onward these can exceed all suffix terms by a polynomial factor.

## Statement

Use the [rooted star convention](README.md). Let $`n\ge r\ge3`$ and let $`d_1,\ldots,d_{r-1}`$ be positive integers with at least one split, meaning a level $`i`$ with $`d_i>1`$. Assume
```math
 c=d_{r-1},\qquad d_i\le c\quad(2\le i\lt r).
```
The first degree is unrestricted. Write $`D(i,j)=\prod_{i\le t\lt j}d_t`$, $`P_k=D(1,k)`$ and $`D=P_r`$.

In the [conditional support reduction](reduction.md) of [PR 1920](https://github.com/1337isnot1337/solved-conjectures/pull/1920), a relation $`R\subseteq[n]^r`$ is obstructing if every coordinate order admits a test. A test consists of a split $`i`$ and a position $`j>i`$ such that for every assignment to the first $`i`$ coordinates at most $`D(i,j)`$ values can occur at position $`j`$. Write $`M`$ for the maximum size of an obstructing relation.

For $`D\le n`$ define
```math
 F=\max_{\substack{1\le i\lt r\\d_i>1}}n^i D(i,r)^{r-i},
 \qquad A_k=n^{r-k}P_k^{k-1}P_{k+1},
 \qquad B=\max\left\{F,\max_{2\le k\lt r}A_k\right\}.
```
For $`D>n`$ put $`B=n^r`$.

**Theorem.** With $`C=2r!(r^2+1)`$, $`U=2r^r(r^2C)^{r!}`$ and $`V=(2r)^r(4r!)^{r!}`$,
```math
 E_r(n,d)\le U M,\qquad M\le B,\qquad
 B\le\max\{(4r)^r,V\}\, E_r(n,d).
```
Thus both maxima have order $`B`$ up to factors depending only on $`r`$. Moreover, if $`D\le n`$ and $`B>F`$ then $`M=B`$ exactly. For $`D\ge n`$ we have $`M=B=n^r`$. Indeed the first split and the final position give a test on the full relation, and at $`D=n`$ the corresponding suffix gives $`F=n^r`$.

## Lower bounds

The [finite reduction](direct.md#two-sided-reduction) gives $`M\le V E_r(n,d)`$ and $`E_r(n,d)\le U M`$. From now on assume $`D\le n`$. The [suffix construction](intervals.md#proof) gives $`F\le(4r)^r E_r(n,d)`$.

Suppose $`d_1>1`$. Mark $`k`$ coordinates and give each a common index from $`[d_k]`$ and an independent private symbol from $`[P_k]`$. This uses only $`P_{k+1}\le n`$ symbols per marked coordinate. Leave the others unrestricted. The count is exactly
```math
 n^{r-k}d_k P_k^k=A_k.
```
In any order let $`h`$ be the position of the last marked coordinate. If $`h=k`$ then the first coordinate is marked and fixes the common index, leaving at most $`P_k`$ possibilities. If $`h>k`$ the whole alphabet there has size $`P_{k+1}\le P_h`$. Either way the test from position one to $`h`$ works. These terms occur in the [earlier polynomial formula](small.md#the-formula) by taking $`p=k`$, $`k_k=1`$ and $`k_j=0`$ for $`j>k`$. The common index realizes the count without rounding.

If $`d_1=1`$, then $`c>1`$ and for $`2\le k\lt r`$ we have $`P_k\le c^{k-2}`$ and $`c P_k\le D\le n`$. Hence
```math
 P_k^{k-1}\le(cP_k)^{k-2}\le n^{k-2},
 \qquad A_k\le n^{r-1}\le n^{r-1}c\le F.
```
This proves $`B\le\max\{F,M\}`$, giving the remaining lower bound and the exactness assertion once we prove $`M\le B`$.

## Greedy orders with a prescribed start

Suppose $`|R|>B`$ for some obstructing relation. The cost of reading a coordinate is the largest number of values it can take over assignments to the already known coordinates. Knowing more coordinates can only reduce this cost. Multiplying successive cost bounds gives an upper bound for $`|R|`$.

Begin at any coordinate $`x`$, then always choose a remaining coordinate of least cost. For a test $`i,j`$ in this order the coordinate at position $`j`$ is available throughout steps $`i+1,\ldots,j`$, with cost at most $`D(i,j)`$. By the [greedy interval argument](intervals.md#proof) all those steps have that same bound.

A test ending at $`r`$ would give $`|R|\le F`$. If $`i\ge2`$ and $`j\lt r`$, put $`m=j-i`$ and $`Q=D(i,j)`$. Then $`c\ge d_i>1`$, $`Q\le c^m`$ and $`cQ\le D\le n`$, giving
```math
 |R|\le n^{r-m}Q^m
 \le n^{r-m}c(cQ)^{m-1}
 \le n^{r-1}c\le F.
```
Thus for each $`x`$ we have a test from one to some $`2\le k_x\lt r`$. Let $`C_x`$ consist of the first $`k_x`$ coordinates in that order. Whenever the known set $`W`$ contains $`x`$ but misses part of $`C_x`$, the first unread member of $`C_x`$ still costs at most $`P_{k_x}`$, since its entire earlier prefix lies in $`W`$.

## Combining the orders

Choose an inclusion-minimal nonempty set $`X`$ satisfying $`C_x\subseteq X`$ for every $`x\in X`$. Such a set exists since the full coordinate set qualifies. Let $`K=\max_{x\in X} k_x`$, so $`K\le |X|`$. As soon as the known set $`W`$ meets $`X`$, we can finish reading $`X`$ at cost at most $`P_K`$ per step. Indeed, while $`W\cap X`$ is a proper subset of $`X`$, minimality gives $`z\in W\cap X`$ with $`C_z\not\subseteq W`$. Apply the preceding rule at $`z`$.

If $`|X|>K`$, start with one member of $`X`$ and read $`K`$ more by this rule. Allowing $`n`$ choices elsewhere gives $`|R|\le n^{r-K}P_K^K\le A_K`$, a contradiction. Thus $`|X|=K\lt r`$.

Take $`y\notin X`$, put $`Y=C_y`$ and let $`j=\max\{K,|Y|\}`$. Read $`y`$ freely. If $`X`$ and $`Y`$ are disjoint, also read one member of $`X`$ freely. Otherwise read members of $`Y`$ by the rule at $`y`$ until first meeting $`X`$. In both cases finish $`X`$ immediately, then read the remaining members of $`Y`$ by the rule at $`y`$.

Exactly $`K-1`$ steps to finish $`X`$ cost at most $`P_K`$ each. The rule at $`y`$ gives $`g`$ further steps at cost at most $`P_j`$, where $`g=|Y|-1`$ in the disjoint case and $`g=|X\cup Y|-K`$ otherwise. Thus $`g\ge1`$ and $`g\ge j-K`$. Since $`j\lt r`$ we have $`cP_j\le n`$. Also $`P_j\le P_{K+1}c^{g-1}`$ because every factor after $`P_{K+1}`$ is at most $`c`$. Consequently
```math
 P_j^g\le P_{K+1}(cP_j)^{g-1}\le P_{K+1}n^{g-1},
 \qquad
 |R|\le n^{r-K+1-g} P_K^{K-1}P_j^g\le A_K.
```
This final contradiction proves the theorem.

## Comparison

Take $`r=7`$, $`n=17`$ and $`d=(6,1,1,1,1,2)`$. The largest suffix gives $`F=17\cdot12^6=50\,761\,728`$, whereas the marked pair gives $`M=A_2=17^5\cdot6^2=51\,114\,852`$.

For fixed $`r\ge7`$ and integers $`x\ge2`$, take $`n=x^7`$, $`d_1=x^4`$, $`d_2=d_{r-1}=x`$ and all other degrees one. Here $`D=x^6`$. Dividing by $`n^r`$, the three suffix terms are $`x^{-(r-1)}`$, $`x^{-5(r-2)}`$ and $`x^{-6}`$. The marked terms after the same division are $`x^{-5}`$ for the pair, $`x^{-2k}`$ for $`3\le k\le r-2`$ and $`x^{1-2k}`$ for $`k=r-1`$. Therefore
```math
 M=A_2=x^{7r-5},\qquad F=x^{7r-6}.
```
The earlier upper estimates are larger by powers of $`x`$.

* The [greedy interval bound](intervals.md) includes $`n^{r-1}d_1=x^{7r-3}`$.
* At the root of the [recursive bound](chains.md), the pivot is one of $`1,2,r-1`$, so the exponent of $`D`$ is at most three. Every pivot gives a term at least $`n^{r-3}D^3=x^{7r-3}`$.
* The [large-product estimate](large.md) has error term $`n^{r-2}(D/x)^2=x^{7r-4}`$ and the [successive suffix estimate](suffix-entropy.md) includes $`n^{r-2}D^2=x^{7r-2}`$.

## Verification

The [Lean statement](StarFirst.lean) uses the [suffix and marked terms](StarFirstDefs.lean), the [marked construction](StarFirstLower.lean), [prescribed starts](StarFirstGreedy.lean), [counting consecutive choices](StarFirstExposure.lean), [the minimal closed set](StarFirstClosure.lean) and [the product estimate](StarFirstCost.lean). The [verifier](verify_suffix.sh) expands the bounds, checks the full relation and marked construction, and verifies the example on 17 symbols. The comparison for variable $`x`$ is a written calculation. The exact maxima asserted here concern relations. The Turán number is determined up to factors depending on $`r`$, and the general question for arbitrary degrees remains open here.

With the pinned dependencies built, run from the repository root.
```sh
cd lean
lake env bash ../research/generalized-stars/verify_suffix.sh
```
