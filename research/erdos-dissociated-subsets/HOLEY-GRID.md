# Dissociated subsets in progressions with arbitrary deletions

[Problem 963(ii)](https://www.erdosproblems.com/963) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1101) · [Screening](screening.md) · [Finite checker](holey_grid.py)

**Computer-assisted partial theorem, 12 December 2026.** Write $`d(X)`$ for the largest number of elements we can select from $`X`$ with all their subset sums distinct. Let $`b=2^\ell`$ with $`\ell\ge0`$. Take **any** $`32b`$ or more terms of a positive real arithmetic progression

```math
 X\subseteq \{A+Di:0\le i\lt37b,\ i\in\mathbb Z\},\qquad A,D\gt0 .
```

Then $`d(X)\ge\ell+6`$. If no ternary zero relation on $`X`$ has coefficient sum one, then **$`d(X)\ge\ell+7`$**. This extra condition holds in particular for sets of odd integers. For example, any 32 of 37 consecutive positive odd integers contain seven with distinct subset sums. The deleted positions can all form a single long gap.

The [positive-set version](screening.md) of [Erdős's 1965 question, p. 188](https://old.renyi.hu/~p_erdos/1965-02.pdf#page=8) asks for $`|X|\le 2^{d(X)}-1`$ without restriction on $`X`$. The first bound proves this throughout the displayed range, since $`37b\lt64b`$. The second gives the stronger $`|X|\le 2^{d(X)-1}`$ used in the [valuation-class reduction](AFFINE-ENDS.md). The argument puts no bound on the ratio of the extremes or the size of the largest gap relative to the average, unlike the sufficient conditions in [weighted trees](WEIGHTED-TREE.md) and [moving median](MOVING-MEDIAN.md). It does require density in a progression of the specified length.

## Affine selection in a column

A ternary relation has coefficients in $`\{-1,0,1\}`$. Dissociation is equivalent to absence of nonzero ternary zero relations, by cancelling common terms of two subset sums. Affine dissociation excludes just the nonzero ones with coefficient sum zero.

Use indices $`i=qb+r`$ with row $`0\le q\lt37`$ and column $`0\le r\lt b`$. A cell is occupied when $`A+Di\in X`$. In one column let $`H`$ be its number of empty cells. For parameters $`(a,c)`$, call a row $`q`$ eligible if it belongs to an affinely dissociated set $`B`$ of $`5+a`$ occupied row numbers in the column such that

```math
 \sum_{x\in B}|x-q|+c\le aq .
\tag{1}
```

The finite calculation gives these lower bounds for the number $`G`$ of eligible rows.

| $`a`$ | $`c`$ | Inequality | Deletions checked |
| --- | --- | --- | --- |
| 1 | 0 | $`G+2H\ge11`$ | $`0\le H\le5`$ |
| 2 | 4 | $`G+2H\ge16`$ | $`0\le H\le7`$ |

Run the following command in this directory.

```sh
python3 -I -O -B holey_grid.py
```

The [checker](holey_grid.py) produces a family of candidate sets. The search for candidates can discard sets freely, since we only use a lower bound. Before counting any candidate it checks distinctness, cardinality, range and affine dissociation. For the latter it tests that each fixed-size layer of subsets has distinct sums up to half the cardinality. The other layers follow by complementation. It tests (1) separately for each prospective pivot.

One bit per candidate records which candidates use a given row, and a second family of masks records which candidates witness eligibility at that row. Starting with all candidates, delete each set of rows of the indicated sizes in increasing order, clearing all candidates using a deleted row. Count a pivot only if its witness mask meets the surviving mask. The program stops with an error on any shortfall and checks the number of deletion sets at each size against the binomial coefficient. For more deletions the inequalities are automatic.

## Horizontal choices and their cost

Fix a row. Let $`R`$ be its occupied columns and $`h=b-|R|`$. At $`r\in R`$ we seek an occupied column $`r_i`$ with $`\nu_2(r_i-r)=i`$ for each $`0\le i\lt\ell`$. Call $`r`$ complete if all these choices exist. For a complete pivot use nearest choices and write $`F(r)=\sum_i|r_i-r|`$.

**Row lemma.** At most $`8h/7`$ occupied pivots are incomplete or have $`F(r)\gt4b`$.

For $`1\le m\le\ell`$ partition the row into consecutive blocks of $`2^m`$ columns. For each occupied $`r`$ let $`u_m(r)`$ count the distinct valuations of nonzero differences from $`r`$ to occupied columns in its block. Each such valuation is less than $`m`$. Put $`d_m(r)=m-u_m(r)`$.

Within any nonempty block split occupied columns successively by their low binary digits, skipping digits constant in the current part. At a pivot the number of actual splits on its path equals $`u_m(r)`$. Indeed each split supplies the first differing bit of another column, and every first differing bit supplies a split. Halving mass at every split gives $`\sum_r 2^{-u_m(r)}=1`$ in that block. Summing over the blocks yields

```math
 \sum_{r\in R}(2^{d_m(r)}-1)\le b-|R|=h .
\tag{2}
```

At $`m=\ell`$ this bounds the number of incomplete pivots by $`h`$. The case $`\ell=0`$ is automatic, with no choices required.

For a complete pivot, let $`j`$ be the smallest block exponent at which level $`i`$ is represented. Since the difference is divisible by $`2^i`$ and shorter than $`2^j`$, its nearest possible cost satisfies

```math
 |r_i-r|\le 2^j-2^i
 =2^i+\sum_{m=i+1}^{j-1}2^m .
```

The blocks are nested. At each $`m`$ exactly $`d_m(r)`$ levels below $`m`$ have yet to occur. Summing gives

```math
 F(r)\le b-1+\sum_{m=1}^{\ell-1}2^m d_m(r).
\tag{3}
```

For nonnegative integers $`d`$, $`2^d-1\ge4d-5`$ by the line through the values at 2 and 3. Thus $`F(r)\gt4b`$ forces

```math
 \sum_{m=1}^{\ell-1}2^m(2^{d_m(r)}-1)
 \gt 12b-5(b-2)\gt7b .
```

By (2) the sum of these nonnegative charges over the row is at most $`(b-2)h`$ for $`\ell\ge1`$. At most $`h/7`$ complete pivots can be this expensive. This proves the row lemma.

## Combining the two selections

Suppose every nonzero coefficient sum in a ternary zero relation has magnitude at least two. Write $`E`$ for the total number of empty cells, so $`E\le5b`$. Summing the second column inequality gives at least $`16b-2E`$ eligible cells. Since

```math
 16b-2E-\tfrac87 E\ge\tfrac27 b\gt0 ,
```

the row lemma supplies an eligible cell $`(q,r)`$ with a complete horizontal selection of cost at most $`4b`$.

Use its seven vertical points and its $`\ell`$ horizontal choices. These are distinct because each horizontal difference has its own valuation below $`\ell`$, while vertical differences are multiples of $`b`$. With $`p=qb+r`$ the selected indices satisfy

```math
 \sum_i |i-p|\le b\sum_{x\in B}|x-q|+4b\le2qb .
\tag{4}
```

A ternary zero relation among the selected progression terms with coefficient sum $`s\ne0`$ would give

```math
 2(A+Dp)\le |s|(A+Dp)
 =D\left|\sum_i\varepsilon_i(i-p)\right|
 \le 2Dqb ,
```

contrary to $`A\gt0`$. In a balanced relation the sum of the signed index differences is zero. If any horizontal coefficient is used, the unique term of lowest valuation cannot cancel. On the vertical points alone the relation contradicts affine dissociation of $`B`$. This proves the stronger bound.

## Passing to arbitrary positive progressions

We prove the first bound by induction on $`\ell`$. For $`\ell=0`$ at most five of the 37 rows in the sole column are missing. The first column inequality gives an eligible six-set. Its affine dissociation excludes balanced relations, and (1) with $`a=1,c=0`$ excludes every other zero relation by the same argument as (4), using $`|s|\ge1`$.

Now let $`\ell\ge1`$. If there is no zero relation of coefficient sum one, the stronger bound applies, since a relation of sum minus one could be negated. Otherwise dividing such a relation by $`D`$ shows that $`A/D`$ is an integer. Scale by $`1/D`$ to obtain a set of positive integers in $`37b`$ consecutive positions. Each parity has $`37b/2`$ available positions. At least one parity has at least $`16b`$ occupied positions.

If these are odd, apply the stronger bound to that progression with $`b/2`$ to obtain $`(\ell-1)+7=\ell+6`$ points. If these are even, halve them and apply induction with $`b/2`$ to obtain $`\ell+5`$ points. Double them back and append any occupied odd point, which exists since $`37b/2\lt32b`$. A ternary zero relation cannot use that odd point by parity. This completes the induction.

## A smaller version without a finite search

The same row lemma gives a short hand proof for a denser range. Let $`b=2^\ell`$ again. Take at least $`128b`$ occupied positions in a positive progression of length $`132b`$, and assume there is no ternary zero relation of coefficient sum one. Then $`d(X)\ge\ell+9`$.

Use rows $`0,\ldots,131`$ and the offsets

```math
 T=(0,1,2,4,7,13,24,46,88).
```

These are the first nine terms of the sequence used in [moving median](MOVING-MEDIAN.md). They are affinely dissociated. For each proper nonempty prefix the largest ternary sum with coefficient sum one is obtained by taking the largest term and then as many outer pairs as possible among the remaining terms, larger minus smaller. The maxima are $`0,1,3,6,12,23,45,87`$, each below the next term. A balanced relation with its last nonzero coefficient oriented negatively would violate this bound.

For $`90\le t\le131`$ use rows $`t-T`$ and pivot $`t-4`$ in one column. This gives $`42b`$ candidate pivots. A missing cell spoils at most nine by hitting their vertical sets. At most $`8E/7`$ occupied pivots fail the row lemma. Since $`(9+8/7)4b\lt42b`$, some choice works. The vertical cost in row units is $`\sum_{x\in T}|x-4|=167`$. As $`167+4\le2(t-4)`$, the proof of (4) applies unchanged.

The method does not settle arbitrary sparse sets. The finite column inequalities above are computer-assisted. No independent review or Lean verification is claimed.
