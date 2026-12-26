# Ordering arbitrary lists of splits

**Partial result for [#1893](https://github.com/1337isnot1337/solved-conjectures/issues/1893).** We give a recursive upper bound for arbitrary uniformity and determine the order up to constants for two classes of separated splits and for sufficiently many initial levels of degree one. The number of splitting levels and their degrees are unrestricted in these classes.

Use the [generalized star and Turán number](README.md) of [Bucić, Draganić, Sudakov and Tran, Question 6.4](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=28). This builds on the reduction, lower constructions and set selection argument in [PR 1920](https://github.com/1337isnot1337/solved-conjectures/pull/1920). See the [source record](sources.md) for earlier results.

Write $`1\le i_1<\cdots<i_k<r`$ for the levels with $`d_{i_j}>1`$. Assume $`k>0`$. Set
```math
 i_{k+1}=r,\qquad m_j=r-i_j,\qquad
 P_j=\prod_{h=1}^j d_{i_h},\qquad Q_j=\prod_{h=j}^k d_{i_h}.
```
Use the [conditional support reduction](reduction.md) and write $`M`$ for its maximum size of an obstructing relation on $`r`$ coordinates. If $`P_k\ge n`$ the answer is already $`M=n^r`$. Assume $`P_k<n`$. Put
```math
 L_\mathrm{pre}=\max_{1\le j\le k} n^{r-i_j-1}P_j^{i_j+1},
 \qquad
 L_\mathrm{suf}=\max_{1\le j\le k} n^{i_j}Q_j^{m_j}.
```
The [earlier constructions](small.md#proof-of-every-lower-bound) give $`M\gg_r\max(L_\mathrm{pre},L_\mathrm{suf})`$. For a prefix term restrict any $`i_j+1`$ coordinates to $`P_j`$ symbols each and test their last member from the first split. For a suffix term use the polynomial construction with all $`r`$ coordinates and $`q_u=n`$ for $`u<i_j`$, $`q_u=Q_j`$ afterwards. Test the final coordinate from $`i_j`$.

**Consequences.** In each row the given order holds uniformly for $`n\ge 2r`$ and all prescribed degrees under the above assumptions, with constants depending only on $`r`$.

| Sufficient condition | Order of the generalized star Turán number |
| --- | --- |
| $`i_{j+1}\ge 2i_j+1`$ for all $`1\le j\le k`$ | $`L_\mathrm{pre}`$ |
| $`m_0=r`$ and $`m_{j-1}\ge 2m_j-1`$ for all $`1\le j\le k`$ | $`L_\mathrm{suf}`$ |
| $`r\ge H(m_1,\ldots,m_k)`$, with $`H`$ defined below | $`L_\mathrm{suf}`$ |

In the last row the distances between consecutive splits can be arbitrary. Holding the tail after the first split fixed, the bound applies from a finite number of **initial** degree-one levels onward. This complements [stabilization under trailing padding](stability.md). It identifies the order directly. The thresholds given here need not be sharp.

## A recursive bound without separation assumptions

For $`0\le l<u\le r`$, let
```math
 D(l,u)=\prod_{l\lt i\lt u}d_i,\qquad p(l,h,u)=\min(h-l+1,u-h).
```
Define $`T(l,u)=0`$ if there is no split strictly between $`l`$ and $`u`$. Otherwise use
```math
 T(l,u)=\min_{\substack{l\lt h\lt u\\d_h>1}}
 \max\left\{T(l,h),\ T(h,u),
 n^{r-p(l,h,u)} D(l,u)^{p(l,h,u)}\right\}.
```
Then **$`M\le T(0,r)`$**. The recurrence evaluates $`O(k^3)`$ candidate terms after the split positions and interval products are known. Binary powering takes $`O(\log r)`$ arithmetic operations per term.

For a threshold $`q`$ call $`W\subseteq V`$ safe if every $`y\in W`$ satisfies
$`\Delta_R(y\mid V\setminus W)>q`$. This is the [safety argument of the large-product proof](large.md#the-long-tests-and-the-other-tests). In particular the conditioning uses the complement in **all** $`r`$ coordinates, even in a recursive subproblem. Safe sets are closed under unions. If $`|R|>n^{r-p}q^p`$, every $`p`$-set contains a nonempty safe subset. Otherwise one specifies the complement freely and then all $`p`$ coordinates successively with at most $`q`$ choices each.

In any $`N`$-element subground one can therefore select a safe set of size $`w`$ if
```math
 |R|>n^{r-p}q^p,\qquad p=\min(N-w+1,w),\qquad 1\le w\le N.
```
This is the [set selection fact](large.md#a-set-selection-fact) for one exact size, using the Frankl–Katona intersection lemma as in [Bradač, Bucić and Sudakov, Proposition 6](https://people.math.ethz.ch/~sudakovb/sunflowers-turan-number.pdf#page=7).

Suppose $`|R|>T(0,r)`$. At a node $`(l,u]`$ we have $`u-l`$ coordinates to order and $`|R|>T(l,u)`$. Take a minimizing pivot $`h`$. By the selection fact choose the $`u-h`$ coordinates on the right to be safe at threshold $`D(l,u)`$. Put the remaining $`h-l`$ coordinates on the left. The hypotheses for both children hold by the recurrence. Where there is no internal split, order arbitrarily.

Consider any test from a split $`i`$ to a position $`j>i`$. At the node where these positions first separate, $`l<i\le h<j\le u`$. The conditioning prefix through $`i`$ is disjoint from the selected right block. By safety and monotonicity the target has more than $`D(l,u)\ge D_{ij}`$ choices given this prefix. Thus every test fails in the constructed order. This proves the bound.

Choosing the **last** remaining split each time gives the upper bound
```math
 \max_j n^{r-p_j}P_j^{p_j},\qquad
 p_j=\min(i_j+1,i_{j+1}-i_j).
```
Choosing the **first** each time gives
```math
 \max_j n^{r-q_j}Q_j^{q_j},\qquad
 q_j=\min(m_{j-1}-m_j+1,m_j),\qquad m_0=r.
```
These yield the first two rows of the table.

## Interior pivots can improve both choices

Take $`q=2^h`$ for an integer $`h\ge2`$, $`s\ge2`$ and $`r=qs`$. Use all levels $`s,2s,\ldots,(q-1)s`$ as splits. Let the largest degree be $`x`$, attained at the final split, and suppose $`n\ge x^{q+1}`$. Then
```math
 M\asymp_r n^{r-s}x^s.
```

Indeed, bisect the interval until no internal split remains. At a node of length $`2ts`$ we have $`p=ts`$ and the product is at most $`x^{2t-1}`$. Its term divided by the stated answer is at most
```math
 \left(\frac{x^{2t+1}}{n}\right)^{(t-1)s}\le1,
```
since $`2t\le q`$. The last suffix gives the matching lower bound.

For a comparison put all splitting degrees equal to $`x`$ and $`n=x^{q+1}`$. Divide each bound by $`n^r`$. The new answer has order $`x^{-qs}`$. Taking the first or last split at the root already incurs $`x^{-2(s+1)}`$ or $`x^{-2s}`$ respectively. The [large-product bound](large.md) gives $`x^{-6}`$ since the largest proper product is $`x^{q-2}`$. Its first two terms are $`x^{-2(q-1)s}`$ and $`x^{-qs}`$ and the inner maximum is empty. Thus the improvement over that upper bound is a factor $`x^{qs-6}`$.

## A threshold for an arbitrary fixed tail

Write $`R_j(s,t)`$ for the ordinary two-colour Ramsey number on $`j`$-subsets, with red target size $`s`$ and blue target size $`t`$. Set
```math
 H_1=2m_1-1,\qquad H_j=R_{m_j}(H_{j-1},2m_j-1)
 \quad(2\le j\le k),\qquad H=H_k.
```
Only finiteness is needed. For an explicit upper bound for $`R_j(s,t)`$, put $`z=\max(s,t)`$, $`A_1=2z-1`$, $`A_j=(a+1)2^{\binom{a}{j-1}}`$ with $`a=A_{j-1}`$. Indeed select $`a`$ points one by one. As each new $`(j-1)`$-subset of the selected points appears, restrict the unchosen reservoir to the larger colour class of its extensions. The $`a`$ removals and at most $`\binom{a}{j-1}`$ halvings leave at least one point. Colour each $`(j-1)`$-subset by its retained extension colour and apply induction. Every $`j`$-set on the resulting $`z`$ points has the colour of its first $`j-1`$ points.

Suppose $`|R|>L_\mathrm{suf}`$. In any subground of size $`2m_j-1`$, the selection fact gives an $`m_j`$-set safe at threshold $`Q_j`$. Colour such safe sets red, and all other $`m_j`$-sets blue. Starting with $`H_k`$ coordinates, for $`j=k,k-1,\dots,2`$ restrict to $`H_{j-1}`$ coordinates on which **every** $`m_j`$-set is red. The forbidden blue alternative was just excluded. In the last subground choose a safe $`m_1`$-set. Inside it choose any nested chain of subsets of the remaining sizes.

Use the chain as successive suffixes, so that after the first $`i_j`$ positions the remaining $`m_j`$ coordinates are safe at threshold $`Q_j`$. This defeats every test starting at $`i_j`$. Hence $`M\le L_\mathrm{suf}`$.

## Two consecutive splits with a single-exponential threshold

If there are just two splits, $`m_1=c+1`$ and $`m_2=c`$, the third row holds already for $`c\ge2`$ and
```math
 r\ge c+\sum_{j=1}^c(c+1-j)\binom{2c-1}{j}.
```
For $`c=1`$ the second row applies.

Indeed suppose $`|R|>L_\mathrm{suf}`$ and $`R`$ obstructs. Let $`\mathcal F`$ be the family safe at threshold $`Q_1`$. It cannot contain nested sets of sizes $`c,c+1`$, since $`Q_1\ge Q_2`$ and these sets would give the two required suffixes.

For $`1\le j\le c`$, each $`(j-1)`$-set is contained in at most $`c+1-j`$ members of $`\mathcal F`$ of size $`j`$. Otherwise the unions of the first $`c+1-j`$ and the first $`c+2-j`$ distinct extensions would give the forbidden nested pair. Counting incidences, the fraction of $`j`$-sets in $`\mathcal F`$ is at most $`(c+1-j)/(r-j+1)`$.

A uniform random $`(2c-1)`$-set therefore contains on average at most
```math
 \sum_{j=1}^{c}\binom{2c-1}{j}\frac{c+1-j}{r-j+1}<1
```
nonempty members of $`\mathcal F`$ of size at most $`c`$. Take a set containing none. Every $`(c+1)`$-subset of it must itself belong to $`\mathcal F`$, since $`|R|>n^{r-c-1}Q_1^{c+1}`$. The selection fact gives a $`Q_2`$-safe $`c`$-set there. Extend it by one point and use these two suffixes, a contradiction.

## Checks and scope

Run `python3 chains_check.py` from this directory with Python 3.10 or newer. The [checker](chains_check.py) compares the formulas on 6,544 lists of degrees and orders through uniformity eight and verifies 24 examples of strict improvement. It tests the extension count in 1,143 cases on union-closed families with at most four points and the threshold estimate for $`2\le c\le64`$. These are finite checks of written proofs. The constant-factor answer for arbitrary lists in arbitrary uniformity remains open here.
