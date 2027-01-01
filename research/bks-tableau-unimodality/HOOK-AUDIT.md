# Checking the exceptions and finite ranges in BKS 8.1

[Tracking issue #1709](https://github.com/1337isnot1337/solved-conjectures/issues/1709) · [Proposed classification](CLASSIFICATION.md) · [Original finite calculation](FINITE.md)

This audit concerns [Billey, Konvalinka and Swanson, Conjecture 8.1](https://arxiv.org/pdf/1905.00975#page=24). The Lean theorem [`HookAudit.Cells.exceptions`](HookCells.lean) proves the **exception direction**. It uses increasing fillings throughout. For the four infinite families and the forty sporadic shapes, including transposes, the proof passes through words recording the rows or columns of the entries. This direction requires no numerical output. Excluding further exceptions also requires the other parts of the proposed classification.

Lean proves **both directions** of the classification for every shape with [at most four cells](#both-directions-for-up-to-four-cells) or with [five](#a-direct-sign-proof-with-five-cells-outside-a-row), [six](#six-cells-outside-a-row) or [seven](#seven-cells-outside-a-row) cells outside its longest row or column.

The Lean theorem [`HookAudit.Formula.check`](HookSign.lean) proves correctness of the sign test from the diagram for any individual partition in the four finite ranges. It uses the [derivation of Stanley’s hook formula](#deriving-the-hook-identity) from the corner recursion.

The separate computational check uses [the proposal at b7b2ab3](https://github.com/1337isnot1337/solved-conjectures/tree/b7b2ab3f564fd2154ff9f88f35c884112f250135/research/bks-tableau-unimodality) for the division into ranges. The finite check covers **66,799,333 orientations** and **71,902,645,439 adjacent comparisons**. It includes the following four disjoint ranges, with $`n`$ the number of cells and $`m`$ the number off a longest row or column.

| Range | Orientations | Comparisons | Orientations with a descent in the first half |
| --- | ---: | ---: | ---: |
| $`1\le n\le80`$ | 63,978,096 | 65,317,900,980 | 334 |
| $`81\le n\le599`$, $`5\le m\le6`$ | 9,342 | 8,753,583 | 0 |
| $`81\le n\le299`$, $`7\le m\le26`$ | 2,562,738 | 4,977,597,619 | 0 |
| $`81\le n\le339`$, $`m\ge27`$, at most four cells below the second row | 249,157 | 1,598,393,257 | 129 |

We take width at least height. When the two are equal, both orientations of a nonsymmetric diagram occur. The 334 in the first row give 330 shapes up to transposition. These are precisely the conjectured exceptions in that range, including all forty sporadic shapes. The last row has the rectangles $`(a,a)`$ for $`41\le a\le169`$. A shape may have several descents.

## Two ways to count the work

[The expansion](hook_audit.cpp) starts by fixing the size and first three row lengths, padded with zeros. For width $`L`$, if $`s`$ cells remain to be placed in at most $`t`$ rows, the next row must have length between $`\lceil s/t\rceil`$ and the smaller of $`s`$ and the last row length. Use $`t=L`$ minus the number of rows already filled. Every allowed shape has a unique sequence of choices. The tests on the first three rows enforce the range and the same capacity restriction.

[The counting check](hook_audit.py) instead counts diagrams in a box, separating those with a full first row from those without. For a diagram $`(L,\nu)`$ with $`m`$ cells below that row, the degree satisfies

```math
D(L,\nu)=D(\nu)+(L-1)m.
```

Indeed removing the row removes $`L`$ hooks with sum $`L(L+1)/2+m`$, while the sum of the numerator degrees drops by $`L(L+1)/2+Lm`$. Track the diagram count, sum of degrees and number of odd degrees. A shift by an odd integer interchanges odd and even counts. Half the difference of the last two statistics is the number of comparisons. Check both totals **at each size**. In the second and third ranges the tail is any partition of $`m`$. In the fourth, fix also the second row and count partitions of the remaining zero to four cells.

## Checking a sign using the full hook multiset

Write $`F`$ for the shifted major-index polynomial. Use [Stanley's formula as quoted by BKS](https://arxiv.org/pdf/1905.00975#page=3) and [the normalization here](PROOF.md#setup). The coefficient at $`k`$ of $`(1-q)F`$ is the difference of the coefficients at $`k`$ and $`k-1`$ of $`F`$. By symmetry a descent at some $`1\le k\le\lfloor D/2\rfloor`$ is equivalent to failure of unimodality.

The original [exact_signs.cpp](exact_signs.cpp) cancels the first row and uses two floating-point filters before its modular fallback. This check computes the hook of **every** cell directly, starting at the bottom, and uses only integer arithmetic. For each $`i`$ start with exponent one for the numerator factor, add one at $`i=1`$ for the differences and subtract one per hook of size $`i`$. Apply the factors $`(1-q^i)`$ in increasing order of $`i`$, repeating each operation according to the absolute exponent. Start the array with constant term one and other entries zero.

* For a positive exponent subtract the entry $`i`$ places earlier, updating from right to left.
* For a negative exponent take running sums in each residue class modulo $`i`$, starting at the left. The new array $`v`$ and old array $`u`$ then satisfy $`v_k-v_{k-i}=u_k`$ with out-of-range negative indices read as zero.

No step needs a coefficient past $`\lfloor D/2\rfloor`$. All intermediate arithmetic may be reduced modulo $`2B`$. Addition carries and subtraction borrows propagate through the unsigned 64-bit words, least significant first. In the borrow computation the exact difference of two words and an incoming borrow belongs to $`[-2^{64},2^{64}-1]`$. Its top bit after reduction modulo $`2^{128}`$ therefore detects a borrow.

Take $`B=2^{255}`$ for the first three ranges and $`B=2^{383}`$ for the fourth. As in [the original bounds](FINITE.md), the final differences have absolute value at most the total number of tableaux. The Robinson–Schensted correspondence bounds this by the square root of the factorial of the size. For a long first row choose the entries off it and apply that bound to the rest of the shape. For the last range choose and order the at most four entries off the first two rows, then choose the entries in the second row. Thus the respective upper bounds are

```math
\sqrt{80!}\lt2^{198},\qquad
\binom{599}{26}\sqrt{26!}\lt2^{197},\qquad
339^4\,2^{339}\lt2^{373}.
```

A final difference is negative exactly when its residue is at least $`B`$. The counting check verifies the size inequalities by integer comparisons. For every reported exceptional orientation it also computes the coefficients of $`F`$ directly with unbounded Python integers, applying all the denominator factors before the numerator factors. It checks nonnegativity, the sum using symmetry and the ordinary hook formula, and **all** the negative difference indices.

## A direct check of the forty sporadic cases

[HookSporadic.lean](HookSporadic.lean) also checks this part of the classification without the hook formula. It uses row words, written in reverse order of the entries. The rows are numbered from zero at the top. The largest entry of a standard tableau must occupy an outer corner. The procedure `tableaux` tries exactly the rows longer than the next row, subtracts one cell from the chosen row and prepends that row number to the word of the smaller tableau. Every choice extends a smaller tableau uniquely. Indeed the cell is added at the end of the row with no cell below, so placing the new maximum there respects the row and column conditions. The empty tableau gives the empty word. The proof checks word lengths and absence of duplicates.

Suppose entry $`n+1`$ lies in row $`p`$. Placing $`n`$ in row $`i`$ contributes $`n`$ to the major index exactly when $`i\lt p`$. Initially take $`p=0`$ so that the largest entry contributes nothing. A table indexed by the remaining shape and $`p`$ collects these contributions, using the same corner choices as the word definition. The theorem `value_eq` proves that the result at any natural number $`q`$ is the sum of $`q^{\mathrm{maj}}`$ over the words.

Compute once at $`q=1`$ to count the tableaux and once at $`Q=2^{24}`$. For each of the forty shapes and their transposes the count is less than $`Q`$. Consequently the coefficient at position $`k`$ is the base-$`Q`$ digit at position $`k`$ of this second integer. The proof of `digit_eq` peels off the zero exponents and decreases the remaining exponents by one. No carries occur between positions.

Each record in `cases81` gives the row lengths, an index of a strict descent and a later index of a strict increase. Both indices refer to the original major indices before any shift. For the transpose, replace comparison index $`i`$ by $`\binom n2+1-i`$ and interchange the two indices. The kernel checks both orientations separately, including the reflected indices. Three shapes are self-transpose, leaving **77 different diagrams**. The theorem `nonunimodal` then excludes **every possible position of the peak** for all 77 coefficient sequences. This step needs neither symmetry nor any external computation. It does not exclude further exceptions outside the list.

The Python check works in the other direction. It inserts 1 through the size of each shape in increasing order and counts the major indices directly. It enumerated **2,002,952 tableaux** of the forty listed shapes before adding the transposes. Every coefficient in all 77 orientations agreed with the hook calculation.

## Checking the infinite exceptions

[HookFamilies.lean](HookFamilies.lean) treats the infinite exceptions from the normalized product identities and finite support. The lemma `symmetric` derives symmetry. Indeed, reversing the coefficient order multiplies each factor by a sign, and the two products contain the same number of factors. Cancelling the positive-degree factors identifies the reversed polynomial with the original one. These cases were already identified by Billey, Konvalinka and Swanson. They discuss proofs for the three even families on [page 24](https://arxiv.org/pdf/1905.00975#page=24) and give Proposition 8.2 for $`(L,2,2)`$ on page 25. We check just **one descent** in the first half for each exception. The following is a one-variable version of the [finite differences used in the proposed proof](THIN.md).

A rectangle with at least two rows and columns has a single hook of length one. So does the numerator in the sense that just one factor has degree one. The equations at 0 and 1 give $`f_0=1`$ and $`f_1=0`$. The lemma `rectangle` uses these two multiplicities, positive degrees and $`D\ge2`$.

For the remaining families, [first-row cancellation](PROOF.md#setup) gives

```math
F(q)\prod_{h\in H}(1-q^h)=\prod_{j\in A}(1-q^j).
```

The table gives the inputs to the four lemmas. Here $`H`$ contains all hooks below the first row, including repetitions. The factor of degree one removed from $`H`$ when computing the differences accounts for $`1-q`$. The last column is the position of a negative difference.

| Tail | First row $`L`$ for $`t\ge0`$ | $`H`$ | $`A`$ | $`D`$ | Position |
| --- | --- | --- | --- | --- | --- |
| $`(2)`$ | $`2t+4`$ | $`1,2`$ | $`L-1,L+2`$ | $`2L-2`$ | $`L-1`$ |
| $`(4)`$ | $`2t+6`$ | $`1,4,3,2`$ | $`L-3,L+2,L+3,L+4`$ | $`4L-4`$ | $`2L-3`$ |
| $`(2,1,1)`$ | $`2t+2`$ | $`1,4,2,1`$ | $`L-1,L+1,L+2,L+4`$ | $`4L-2`$ | $`2L-1`$ |
| $`(2,2)`$ | $`t+6`$ | $`1,3,2,2`$ | $`L-1,L,L+3,L+4`$ | $`4L-2`$ | $`2L-1`$ |

The first line uses the alternating coefficients of $`(1-q^2)^{-1}`$. For the last three lines, let $`x`$ be the coefficients of the reciprocal of the three remaining denominator factors of degrees $`a,b,c`$. Pad with three initial zeros to allow indices down to $`-3`$. Write $`\Delta_p x(i)=x(i+p)-x(i)`$. On the padded sequence $`y`$ the identity $`\Delta_a\Delta_b\Delta_c y=0`$ holds from index zero since $`a+b+c\gt3`$. Commuting the differences and extending each period to a multiple gives $`\Delta_p^3y=0`$ for every common multiple $`p`$.

Expand the four numerator factors at the indicated position. Only the first pair can contribute a product term, and it contributes only on the last line. Every variable term is a value of $`y`$ at an index $`dt+r`$ with $`6d`$ divisible by all three degrees. Thus the displayed difference, viewed as a function of $`t`$, has zero third difference at step six. In each of the six residue classes the kernel checks the initial value, the first forward difference and the vanishing second forward difference. Induction gives the exact difference $`-1`$ on the first three lines. On the fourth line it gives

```math
-\left(\left\lfloor L/6\right\rfloor+\mathbf{1}_{L\equiv4\pmod6}\right).
```

This last value is the drop in [BKS Proposition 8.2](https://arxiv.org/pdf/1905.00975#page=25). The formulas settle the specified negative differences. Other comparisons on these sequences are not needed here. The Python program checks the first eighteen values of $`t`$ on each line and the corresponding transposes by direct expansion.

### Rectangles from increasing fillings

The missing index is an established part of [Billey, Konvalinka and Swanson, *Tableau posets and the fake degrees of coinvariant algebras*, Theorem 1.1](https://arxiv.org/pdf/1809.07386#page=2). The following argument uses only the first of the two missing indices in their theorem.

[HookRectangles.lean](HookRectangles.lean) works directly with a bijection from the cells of an $`h\times w`$ rectangle to $`0,\ldots,hw-1`$, increasing along rows and down columns. Here $`h,w\ge2`$. Index rows from zero. A descent between entries $`j-1`$ and $`j`$ contributes $`j`$ to the major index. Write $`d_i`$ for the number of descents with $`j>i`$. Their sum over $`i`$ is the major index.

If an entry lies in row $`r`$, then $`d_i\ge h-1-r`$. Indeed there is a descent between any two consecutive entries down its column, meaning somewhere between their labels in the full listing of cells by entry. Filling along successive rows gives equality at every cell. Write $`b`$ for the sum of these lower bounds.

Whenever some cell has a strict excess, so does the top cell of its column by the same argument. The first entry then has $`d_0\ge h`$. The second entry also has a strict excess. If its row is $`r`$, we have $`d_1+r\ge d_0`$ since the first jump can add at most one descent and adds none if $`r=0`$. Thus $`b+1`$ is missing. Filling down successive columns gives an index above $`b`$, since a descent remains even after the first column. The coefficient at $`b`$ and a later coefficient are positive, with a zero between. This proves the rectangular exception in 8.1. The stronger assertions about the subsequent increase in 8.3(1) have their own [proof and audit](RECTANGLES.md).

### Four tails from words

[HookRows.lean](HookRows.lean) uses the same words as the forty-case proof. Write $`P_{L,\mu}`$ for the generating polynomial **before** shifting, with first row $`L`$ and tail $`\mu`$, padded by zero rows to four slots. Set it to zero if the first row is too short. The recurrence removes the corner of the largest entry. When the next larger entry is already in row $`p`$, choosing a corner in row $`i`$ contributes the factor $`q^n`$ if $`i\lt p`$, and 1 otherwise, where $`n`$ cells remain before the removal. This is the same calculation as in the finite table, now with integer polynomials.

Take a common multiplier $`W=\prod_{j=1}^4(1-q^j)`$. For each of the four tails and their subdiagrams, prove an identity for $`W P_{L,\mu}`$ by induction in the length of the first row. For example, for $`\mu=(2)`$ one obtains

```math
P_{L,(2)}=P_{L-1,(2)}+P_{L,(1)}-(1-q^{L+1})P_{L-1,(1)}.
```

The last term adjusts the contribution of a top-row corner immediately preceding a bottom-row corner. The base case $`L=1`$ gives zero for $`P_{L,(2)}`$. This yields $`W P_{L,(2)}=q^2(1-q^{L-1})(1-q^{L+2})(1-q^3)(1-q^4)`$. The auxiliary tails for the full calculation are the empty tail, $`(1),(3),(1,1),(1,1,1),(2,1)`$.

The four shifts are 2, 4, 7 and 6 respectively in table order. Remove the extraneous factors of $`W`$ by cancellation in the polynomial ring. Comparing coefficients at the lowest degrees justifies dropping the initial zeros. This supplies the four input identities in the table. The theorem `families` rules out unimodality for the original major indices, including the initial zeros.

For the transpose, use the same lists as **column** heights and the same words to record column indices. In a standard tableau the next entry lies lower exactly when it is weakly to the left. If it were both lower and strictly to the right, a cell between them would need an intermediate entry. If it were weakly above and weakly to the left, the increasing conditions would fail. The column-word version therefore counts the complementary comparisons. Lean proves that the two major indices of a word sum to $`\binom n2`$ and that reversing the coefficient sequence preserves failure of unimodality.

### From the words to increasing fillings

[HookCells.lean](HookCells.lean) describes an increasing filling by listing its cells in decreasing order of their entries. Require that every cell of the diagram occur and no other cell occur. An earlier cell cannot be weakly northwest of a later one, with comparison in both coordinates. This also prevents any repetition. These conditions say exactly that the filling increases along each row and down each column.

The theorem `peel` shows that removing the first cell from such a list is equivalent to taking an outer corner and an increasing filling of the remaining diagram. It proves both directions. The theorem `rows` then gives a bijection to the row words without any hook formula. Counting the preimages of a fixed major index identifies the full distributions.

For consecutive cells, the larger entry is lower if and only if it is weakly to the left. Strict movement both down and right would require an intermediate entry in the cell at the opposite corner of the rectangle. Movement weakly up and weakly left violates the increasing conditions. Swapping coordinates therefore gives the column-word calculation on the transposed diagram. The theorem `exceptions` combines the results for all the listed diagrams, including transposes.

## Deriving the hook identity

[Stanley's formula](https://arxiv.org/pdf/1905.00975#page=4) is the product identity needed in the sign check. Here is a derivation for the same decreasing-entry words used in the direct proofs. It takes place in $`\mathbb Z[q]`$. In particular, division by a polynomial is unnecessary.

Use $`r`$ rows, indexed from zero, allowing empty rows at the bottom. Write $`a_i`$ for their lengths, $`n=\sum_i a_i`$, $`d_i=a_i+r-1-i`$, $`d_i^0=r-1-i`$ and

```math
z(k)=1-q^k,\qquad L(k)=\prod_{j=1}^k z(j),\qquad B(d)=\prod_i L(d_i).
```

Let $`G(a,p)`$ count row words by major index with the extra factor $`q^n`$ if the row of $`n`$ is strictly above row $`p`$. Thus $`G(a,0)`$ is the usual polynomial. Increasing $`p`$ to $`p+1`$ adds

```math
-z(n)G(a-e_p,p)
```

if row $`p`$ ends in a removable corner and zero otherwise. This follows by grouping the words that start with $`p`$. For $`n>0`$ we have $`G(a,r)=q^n G(a,0)`$.

**The determinant.** In [HookDeterminant.lean](HookDeterminant.lean) take $`R(d)_j=q^{dj}`$ for $`0\le j\lt r`$. In the ordinary Vandermonde matrix with rows $`R(d_i)`$, replace the first $`p`$ rows by

```math
R'(d_i)=R(d_i)-z(d_i)R(d_i-1).
```

At zero use $`R'(0)=R(0)`$. Denote the determinant by $`V(d,p)`$. Passing row $`p`$ adds $`-z(d_p)V(d-e_p,p)`$ by linearity. For a blocked corner this vanishes. Either $`d_p=0`$ or the decreased row equals the following row.

To compare the endpoints, multiply column $`j`$ in the fully replaced matrix by $`q^j`$. Its entries are

```math
q^j R'(d)_j=q^d\big(R(d)_j-z(j)R(d)_{j-1}\big)
```

with the last term zero at $`j=0`$. After taking out $`q^{d_i}`$ from each row, the remaining matrix is obtained from the original one by adding multiples of the preceding columns, working from right to left. Since $`\sum d_i=n+\sum j`$, cancellation gives $`V(d,r)=q^n V(d,0)`$.

**Matching the recurrence.** [HookRecurrence.lean](HookRecurrence.lean) proves

```math
G(a,p)B(d)V(d^0,0)=L(n) B(d^0)V(d,p).
```

For the empty diagram the two sides agree. Induct on $`n`$. At each corner, $`B(d)=z(d_p)B(d-e_p)`$ and $`L(n)=z(n)L(n-1)`$. By induction the changes on the two sides as $`p`$ increases agree. Their difference is therefore constant. Its value at $`r`$ is $`q^n`$ times its value at zero, so for $`n>0`$ it vanishes.

**Identifying the factors.** [HookProduct.lean](HookProduct.lean) uses the hook length at column $`b`$ of row $`i`$

```math
h(i,b)=a_i-b+\#\{j>i:a_j>b\}.
```

The hook lengths along a row decrease strictly. They lie in $`[1,d_i]`$ and miss every $`d_i-d_j`$ with $`j>i`$. Indeed $`h(i,b)`$ is strictly greater than that difference for $`b\lt a_j`$, and strictly smaller otherwise. Counting shows that these two lists exhaust the interval. Thus $`B(d)`$ is the product of the hook factors and all the gap factors $`z(d_i-d_j)`$.

The Vandermonde evaluation gives

```math
V(d,0)=q^{\sum_{i\lt j} d_j}\prod_{i\lt j} z(d_i-d_j).
```

Apply this also to the empty diagram and cancel the nonzero factors. The remaining power of $`q`$ is $`s=\sum_{i\lt j} a_j`$. This proves $`G(a,0)\prod_{i,b}z(h(i,b))=q^s L(n)`$, vanishing below the shift and the normalized identity.

Finally [HookSign.lean](HookSign.lean) derives the degree difference from polynomial degrees and removes the padding of zeros at both ends. Its theorem `HookAudit.Formula.check` says that for a partition in one of the four ranges, unimodality of the major-index counts of the increasing fillings is equivalent to an empty list of dips from the computed hook lengths. The theorem takes the shape and range conditions alone. The example $`(4,4)`$ runs this test by kernel reduction.

## Both directions for up to four cells

[HookThin.lean](HookThin.lean) proves `HookAudit.Thin.classification`. For a partition $`(L,\nu)`$ with $`L\ge1`$ and $`m=|\nu|\le4`$, the distribution fails to be unimodal exactly when

* $`L=3`$ and $`\nu=(3)`$,
* $`\nu=(2,2)`$ with $`L`$ other than 3 or 5, or
* $`L`$ is even and $`\nu`$ is one of $`(2),(4),(2,1,1)`$.

The same test works after transposition. For $`1\le L\le5`$ the proof uses `HookAudit.Formula.check` on every allowed tail. In particular $`(3,2,2)`$ and $`(5,2,2)`$ are unimodal. For $`L\ge6`$ the exception proofs above give one direction. For the converse we adapt the [small-aft argument](THIN.md) from the proposal. It suffices to give the nonnegative signs up to the midpoint. The cases with at most two cells off the row use the constant polynomial, a geometric sum, or the indicator of even indices.

For $`m=3,4`$ pad the tail with zeros to length $`m`$ and put $`c_i=i-\nu_i`$ for $`1\le i\le m`$. Cancelling the first row in the hook formula leaves the $`m`$ numerator factors of degrees $`L+c_i`$. Remove one corner hook from the tail to account for the factor $`1-q`$, and call the remaining hook lengths $`H`$. Let

```math
B(n)=[q^n]\prod_{h\in H}(1-q^h)^{-1}
```

with $`B(n)=0`$ for negative $`n`$. [HookSeries.lean](HookSeries.lean) uses the four lists $`(3,2),(3,1),(4,3,2),(4,2,1)`$ for the seven tails still to check. On writing $`n=12w+t`$ with $`0\le t<12`$, the claimed values have the form

```math
V_t+S_t w+Cw(w-1).
```

In particular the second difference at step twelve is independent of $`t`$. Multiplying by the first denominator factor therefore makes this second difference zero once both indices are nonnegative. Further factors preserve that identity past the sum of their degrees, at most twelve in total. The first 36 coefficients of the product suffice to verify that it is one.

Let $`D`$ be the degree after shifting and take $`1\le k\le D/2`$. For $`k<L-3`$ the difference is simply $`B(k)`$. Otherwise set

```math
u=k+3-L,\qquad
v=\begin{cases}
D-2k & (m=3),
\\ D/2-k & (m=4).
\end{cases}
```

[HookTails.lean](HookTails.lean) expands the difference at $`k`$ as

```math
B(k)-\sum_i B(u-3-c_i)+\mathbf 1_{\nu=(3,1),\ v=0}.
```

The last term is the only surviving contribution from pairs of numerator factors in these seven cases. Substitution gives $`k=ru+v-z`$ with $`r=3`$ for three cells, $`r=2`$ for four, and a tail-dependent constant $`z`$ listed in [HookRays.lean](HookRays.lean).

For $`u\ge7`$ the second difference of this expression in $`u`$ at step twelve vanishes. At three cells $`C=0`$. At four cells the leading term contributes four times the second difference of a single subtraction, and there are four subtractions. Increasing a positive $`v`$ by twelve can only increase the leading term and leaves all other terms unchanged. The proof checks the allowed signs for $`0\le u\le18`$, $`0\le v\le21`$ and the slopes from $`u`$ to $`u+12`$ for $`7\le u\le18`$ in the same range of $`v`$. The chosen cutoffs preserve the required lower and parity bounds on $`L`$ when reducing the coordinates. Lean checks these finite steps by kernel reduction.

## A direct sign proof with five cells outside a row

For $`\lambda=(L,\nu)`$ with $`|\nu|=5`$, [HookFive.lean](HookFive.lean) gives the following exceptions, including occurrences with $`L`$ smaller than the first column.

| Tail $`\nu`$ | Row length $`L`$ giving a non-unimodal distribution |
| --- | --- |
| $`(5)`$ | $`5,7,11,15`$ |
| $`(3,2),(3,1,1)`$ | $`3`$ |
| $`(4,1),(2,2,1),(2,1,1,1),(1,1,1,1,1)`$ | none |

Here $`(5,5)`$ is a rectangle, and $`(3,3,1,1)`$ is the transpose of $`(4,2,2)`$. The others occur on the sporadic list. This agrees with the [proposal](CLASSIFICATION.md). At five cells that proof uses both the [finite ranges](FINITE.md) and the [spline comparison](MEDIUM-AFT.md). The argument here uses the first-row cancellation of the proposal and an exact bound on cubic polynomials. It avoids the contour estimates for these seven tails.

### Four reciprocal factors

As in the preceding proof remove a length-one hook of $`\nu`$ to give a multiset $`H`$. Put $`s=\sum_{h\in H}h`$, $`Q=48\prod_{h\in H}h`$, and

```math
Z(n)=Q[q^n]\prod_{h\in H}(1-q^h)^{-1},\qquad x=2n+s.
```

Again $`Z(n)=0`$ for negative indices. For $`n\ge0`$ the formulas in [HookCubic.lean](HookCubic.lean) have the form $`x^3+A_{n\bmod 2}\,x+E_{n\bmod p}`$.

| $`H`$ | $`Q`$ | $`p`$ | $`A_0`$ | $`A_1`$ | Maximum $`\lvert E_j\rvert`$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| $`5,4,3,2`$ | 5,760 | 60 | 36 | −144 | 2,512 |
| $`5,3,2,1`$ | 1,440 | 30 | −39 | −39 | 538 |
| $`4,3,2,1`$ | 1,152 | 12 | −12 | −48 | 272 |
| $`5,2,2,1`$ | 960 | 10 | −4 | −64 | 192 |

The formula has zero fourth difference at step $`p`$ because $`p`$ is even. After multiplication by all four factors, the same identity holds starting at index $`s`$. It therefore suffices to check the coefficients of the product through index $`s+4p`$ against the constant $`Q`$. The four tables pass by kernel reduction. Inverting the factors gives nonnegative coefficients. We will use only

```math
 x^3-144x-2512\le Z(n)\le x^3+36x+2512\quad (x\ge-10).
```

For negative $`n`$, $`x`$ is between $`-10`$ and $`12`$ in this assertion. The same inequalities hold there with $`Z(n)=0`$.

### Expanding the differences

Pad $`\nu`$ to five entries. Write $`r=L+2`$, $`d_i=i-\nu_i-2`$ for $`1\le i\le5`$, so that $`\sum_i d_i=0`$. The numerator degrees are $`r+d_i`$. The degree satisfies $`D+1=5r-s`$. For $`1\le k\le D/2`$ put $`y=5r-s-2k\ge1`$. The scaled difference of consecutive coefficients is

```math
 Z(k)-\sum_i Z(k-r-d_i)+\sum_{i\lt j} Z(k-2r-d_i-d_j).
```

No term with three numerator factors reaches the first half, as $`(L+1-\nu_1)+(L+2-\nu_2)+(L+3-\nu_3)\ge3L+1`$ and $`D\le 5L-1`$. If $`k\lt L-4`$ only the first term matters. Otherwise set $`z=3r-y=2k+s-2r\ge-2`$ and

```math
 M=\sum_i (2d_i)^2,\qquad T=\sum_i (2d_i)^3.
```

Directly on the seven tails, $`0\le M\le200`$, $`T\ge-1440`$. For the ten pair sums $`d_i+d_j`$ the corresponding first three moments of twice the shift are $`0,3M,T`$. Also $`d_i\le3`$ and $`d_i+d_j\le5`$.

### Bounding the difference

[HookEstimate.lean](HookEstimate.lean) handles $`r\ge22`$ and $`ry\ge216`$.

* For $`y>r`$, discard the nonnegative pair terms. The leading cubic and the five subtractions give
  $`(z+2r)^3-5z^3-3zM+T`$.
  The total error is at most $`144(z+2r)+180z+6\cdot2512`$. For $`-2\le z\le2r`$ one has $`(z+2r)^3-5z^3\ge6r^3`$. For nonnegative $`z`$ expand and use $`4z^2\le8rz`$. For negative $`z`$ use $`2r+12z\ge0`$. The difference is thus at least $`6r^3-2136r-16512\ge0`$.
* For $`1\le y\le r`$ all the arguments $`x`$ in the bound are at least $`-10`$. The leading argument is $`5r-y`$, the single arguments are $`3r-y-2d_i`$ and the pair arguments are $`r-y-2(d_i+d_j)`$. On substituting the moments, the cubic parts sum to $`6y(5r^2-y^2-M)`$. This is at least $`21r^2y`$. The total error is at most $`2700r+40192`$, which is smaller since $`ry\ge216`$ and $`r\ge22`$.

[HookFiveSign.lean](HookFiveSign.lean) reduces the rest to $`r\lt22`$ and $`22\le r`$ with $`ry\lt216`$. In the second range $`y\le9`$ and $`k=(5r-s-y)/2`$ must be integral. The certificate tests the scaled differences for the shapes outside the displayed exceptions, and proves failure on each exceptional shape using the general sign theorem. Finally `HookAudit.Five.classification` combines both directions for all tails of size at most five, including transposes.

## Six cells outside a row

For $`\lambda=(L,\nu)`$ with $`|\nu|=6`$, [HookSix.lean](HookSix.lean) gives the following list, again allowing transposition. This completes a direct Lean check of both tail sizes used in the second row of the finite calculation above, including sizes beyond that calculation.

| Tail $`\nu`$ | Row length $`L`$ giving a non-unimodal distribution |
| --- | --- |
| $`(6)`$ | even lengths from 6 through 22 |
| $`(4,2),(4,1,1)`$ | 4 |
| $`(3,3)`$ | 3, 5, 7 |
| $`(2,2,2)`$ | 2, 4 |
| $`(2,1,1,1,1)`$ | 2, 4, 6 |
| $`(5,1),(3,2,1),(3,1,1,1),(2,2,1,1),(1,1,1,1,1,1)`$ | none |

### Five reciprocal factors

This time $`H`$ has five hooks after removing one hook of length one. Set $`Q=384\prod_{h\in H} h`$, keeping the definitions of $`s,x,Z`$ above. [HookQuartic.lean](HookQuartic.lean) gives the formula
$`Z(n)=x^4+A_j x^2+B_j x+C_j`$ for $`n\ge0`$, where $`j=n\bmod p`$.

| $`H`$ | $`Q`$ | $`p`$ | Range of $`A_j`$ | Maximum $`\lvert B_j\rvert`$ | Maximum $`\lvert C_j\rvert`$ |
| --- | ---: | ---: | --- | ---: | ---: |
| $`6,5,4,3,2`$ | 276,480 | 60 | $`[-360,0]`$ | 2,560 | 66,960 |
| $`6,4,3,2,1`$ | 55,296 | 12 | $`[-168,-96]`$ | 512 | 6,912 |
| $`5,4,2,2,1`$ | 30,720 | 20 | $`[-160,-40]`$ | 0 | 6,144 |
| $`6,3,2,2,1`$ | 27,648 | 6 | $`[-144,-72]`$ | 256 | 3,072 |
| $`4,3,3,2,2`$ | 55,296 | 12 | $`[-192,24]`$ | 1,024 | 6,912 |
| $`5,3,3,1,1`$ | 17,280 | 15 | $`[-90,-90]`$ | 320 | 4,185 |

For reproducibility the three entries in a row of a coefficient table can be obtained by quadratic interpolation on $`Z(n)-x^4`$ at $`n=j,j+p,j+2p`$. The verifier needs no interpolation hypothesis. The fifth difference at step $`p`$ vanishes. As for the cubic, multiplying by the five denominator factors and checking through index $`s+5p`$ proves the formula. The bounds in the table and $`2560\lvert x\rvert\le40x^2+40960`$ give

```math
 x^4-400x^2-108000\le Z(n)\le x^4+64x^2+108000 \qquad (x\ge-12).
```

For $`n\lt0`$ and $`x\ge-12`$ we have $`-12\le x\le18`$, where the bounds also hold.

### Quartic comparison

Pad $`\nu`$ to six entries and let $`a_i=i-\nu_i`$, $`d_i=2a_i-5`$, $`r=2L+5`$. Now $`D+1=3r-s`$ and $`y=3r-s-2k\ge1`$ in the first half. The scaled difference is

```math
 Z(k)-\sum_i Z(k-L-a_i)+\sum_{i\lt j} Z(k-2L-a_i-a_j)-Z(k-3L-a_1-a_2-a_3).
```

Indeed $`D\le6L+1`$, and $`a_1+a_2+a_3\ge0`$ while $`a_1+a_2+a_4\ge1`$. Thus only the first triple can occur. It costs at most $`Q`$. For $`k\lt L-5`$ only the leading term occurs. Otherwise $`z=2r-y=2k+s-r\ge-2`$ since $`13\le s\le20`$.

The first four power sums of the $`d_i`$ are $`0,M,T,U`$. Checking the eleven tails gives

```math
0\le M\le310,\qquad -2880\le T\le0,\qquad U\le\min(53734,M^2).
```

For the 15 pair sums they are $`0,4M,2T,3M^2-2U`$. We also have $`d_i\le7`$ and $`d_i+d_j\le12`$ for distinct indices. [HookBounds.lean](HookBounds.lean) proves the following estimates for $`r\ge75`$ and $`ry\ge732`$.

If $`y>r`$, discard the nonnegative pair terms. The quartic terms give
$`(z+r)^4-6z^4-6z^2M+4zT-U`$.
For $`0\le z\le r`$ expansion gives $`(z+r)^4-6z^4\ge r^4`$. For $`-2\le z\lt0`$ use $`35(z+r)\ge34r`$ and $`z^4\le16`$ to get a lower bound of $`17r^4/20`$. The quadratic errors are at most $`1600r^2+64(6r^2+310)`$. Including the triple and the constant errors gives a lower bound
$`17r^4/20-3844r^2-11520r-1106054\ge0`$.

If $`1\le y\le r`$, the arguments $`x`$ for the leading, single and pair terms are $`3r-y,2r-y-d_i,r-y-d_i-d_j`$. Substituting the moments into the quartics gives

```math
24ry(r^2-y^2-M)+10y^4+18My^2+4Ty+3(M^2-U).
```

The negative contributions from $`M,T`$ cost at most $`2r^3 y`$. The sum $`24ry(r^2-y^2)+10y^4`$ is at least $`18r^3y`$ for $`2y\le r`$. For larger $`y`$ it is at least $`10r^3y`$ by $`(r-y)(14r^2+14ry-10y^2)\ge0`$. In the first case $`ry\ge732`$ and in the second $`ry\ge1464`$. Either way the quartic expression is at least $`11712r^2`$. The total error, including the triple, is at most $`11136r^2+3168320`$, which is smaller for $`r\ge75`$.

[HookSixSign.lean](HookSixSign.lean) reduces the remaining signs to $`L\le34`$ or $`1\le y\le9`$ with $`35\le L\le366/y`$ and integral $`k`$. [HookSix.lean](HookSix.lean) checks these for the lengths outside the displayed exceptions. It proves failure on the remaining shapes using the verified list or the general sign test. `HookAudit.Six.classification` combines the cases up to six cells in every size.

## Seven cells outside a row

[HookSeven.lean](HookSeven.lean) proves both directions for every shape with at most seven cells outside a row or column, in every size. For $`\lambda=(L,\nu)`$ with $`|\nu|=7`$ and $`L\ge\nu_1`$, the distribution fails to be unimodal exactly in the following cases, also allowing transposition.

| Tail $`\nu`$ | Exceptional lengths $`L`$ |
| --- | --- |
| $`(7)`$ | 7, 9, 11 |
| $`(5,2),(5,1,1)`$ | 5 |
| $`(3,2,2)`$ | 3, 5 |
| $`(3,1,1,1,1)`$ | 3 |
| Other partitions of seven | none |

These are a rectangle, the transpose of $`(6,2,2)`$ and six sporadic shapes in their applicable orientations. The classification agrees with the [proposed written proof](CLASSIFICATION.md). Here the full range of $`L`$ is covered by a direct sign calculation in Lean. This extends [the proof through six](https://github.com/1337isnot1337/solved-conjectures/pull/3959). Shapes with more than seven cells outside every row and column still require a separate proof.

### A sharp threshold for strict increase

[HookAudit.Seven.strict](HookSeven.lean) proves more for $`|\nu|=7`$. Normalize the major-index counts by subtracting the least attained index. Write $`f_k`$ for the resulting coefficients and $`D`$ for the degree. For every $`L\ge16`$ in either orientation,

```math
\begin{aligned}
 &1=f_0\le f_1,\qquad f_1=f_0\ \Longleftrightarrow\ \nu\in\{(7),(1^7)\},\\
 &f_{k-1}\lt f_k\quad(2\le k\le\lfloor D/2\rfloor).
\end{aligned}
```

The threshold is best possible uniformly over the fifteen tails. For $`(15,7)`$ the degree is 98 and [HookAudit.Seven.sharp](HookSeven.lean) gives $`f_{48}=f_{49}=2721`$. In unshifted indices these are 55 and 56. For odd $`D`$ the two equal central coefficients are related by symmetry, outside the strict comparisons.

There is prior work on the hook case $`\nu=(1^7)`$. Here the normalized polynomial is the Gaussian binomial coefficient with parameters $`7`$ and $`L-1`$. [Pak and Panova, Theorem 6](https://arxiv.org/pdf/1306.5085#page=3) already classify strict increase from the second comparison for this hook when $`L-1\ge2`$. Their exceptional pair $`(7,10)`$ accounts for the tie at step 35 when $`L=11`$. The argument below checks all tails together, including the hook. The [spline proof](MEDIUM-AFT.md) and [finite computation](FINITE.md) in Cinna Davis's project address the weak inequalities in the proposed classification. No priority claim is made for the strict inequalities.

### All ties and drops in the first half

[HookAudit.Seven.steps](HookSeven.lean) locates every tie and drop through the midpoint for shapes with exactly seven cells below the first row and for their transposes. The indices here are the normalized ones, with $`1\le k\le\lfloor D/2\rfloor`$.

* At $`k=1`$ there is a drop by one for one distinct row length, a tie for two distinct lengths and a rise for three or more. This is the usual corner rule for the first comparison.
* From $`k=2`$ on, the table `stalls` in [HookSeven.lean](HookSeven.lean) records the shape and pairs $`(k,f_{k-1}-f_k)`$. A zero entry means a tie. Every step missing from that table is a strict rise. Over the 15 tails and all admissible lengths, 27 shapes in the displayed orientation contribute **38 ties and 11 drops**. Eight drops have size one, two have size two and the largest has size three, at $`k=35`$ for $`(11,7)`$.

For instance, $`(9,7)`$ has a tie at step three and a drop by one at step 27. At $`(15,7)`$ only the final step ties after the first. Across all fifteen tails with $`L\ge12`$, this is the only tie or drop from step two onward. The threshold is uniform over the tails. Individual tails can have smaller thresholds.

### Six reciprocal factors

Pad $`\nu`$ to seven entries. Delete one hook of length one and call the remaining six hooks $`H`$. Write $`s=\sum_{h\in H}h`$, $`r=L+3`$ and $`d_i=i-\nu_i-3`$ for $`1\le i\le 7`$. The numerator exponents are $`r+d_i`$, their sum is $`7r`$ and the normalized polynomial has degree $`D=7r-s-1`$. Define

```math
 Q=11520\prod_{h\in H}h,\qquad
 Z(n)=Q[q^n]\prod_{h\in H}(1-q^h)^{-1},\qquad
 P(x)=3x^5-10\left(\sum_{h\in H}h^2\right)x^3.
```

Use $`Z(n)=0`$ for $`n\lt0`$. For $`n\ge0`$ and $`x=2n+s`$, the [eight hook tables](HookSevenTables.lean) give $`Z(n)=P(x)+a_n x^2+b_n x+c_n`$. Each triple of corrections is a sum of periodic triples of periods at most seven. Conjugate tails use the same table.

To recover the entries, put $`p=\mathop{\mathrm{lcm}}(H)`$. For each $`0\le j\lt p`$ interpolate the quadratic in $`x`$ from $`Z(n)-P(x)`$ at $`n=j,j+p,j+2p`$. For each divisor $`d\le7`$ of $`p`$ in increasing order, average those triples over each residue modulo $`d`$ and subtract the contributions already assigned to proper divisors of $`d`$. Omit zero tables.

[HookWave.lean](HookWave.lean) certifies the entries directly. Multiplying by the six denominator factors gives $`Q`$ at zero and zero at all indices from one through $`s-1`$. From $`s`$ on, each summand after multiplication has zero sixth difference at its own step $`d`$, taking $`d=1`$ for $`P`$. Indeed all the shifted arguments are nonnegative there. Testing its first $`6d`$ values from $`s`$ suffices by induction. This avoids a sixth difference at step 420.

[HookQuintic.lean](HookQuintic.lean) proves the error bound

```math
 \lvert Z(n)-P(x)\rvert\le Bx^2+E\qquad (x=2n+s\ge-22).
```

For nonnegative indices the check over one period uses $`\lvert a_n\rvert+2400\le B`$ and $`b_n^2+9600\lvert c_n\rvert\le9600E`$. Complete the square to bound $`\lvert b_nx\rvert`$ by $`2400x^2+b_n^2/9600`$. For negative indices test $`-22\le x\le s-2`$ directly. The tables also give $`17\le s\le27`$ and $`Z(n)\le60000000`$ for $`n\le1`$.

### Three intervals

Set $`x=2k+s`$. By first-row cancellation, the difference at $`k`$ multiplied by $`Q`$ is a sum over subsets of the seven numerator exponents. A subset of size $`j`$ with offset sum $`d`$ contributes $`(-1)^j Z(k-jr-d)`$. In the first half $`x\le 7r-1`$. Below $`2r-1`$ only the empty subset contributes, since $`d_i\ge-9`$.

For strictness in this initial range, $`Z(2),\ldots,Z(8)`$ are positive in every table. For any $`h\in H`$ the sequence $`Z(k)-Z(k-h)`$ is nonnegative by cancellation of that factor, so positivity propagates from this interval since $`1\le h\le7`$. At lengths $`L\ge16`$ every numerator exponent exceeds one. The first difference then vanishes exactly when $`Z(1)=0`$, which the tables check for each tail.

Every subset has $`-10\le d\le10`$. For $`r\ge R`$, where each threshold in [HookSevenCases.lean](HookSevenCases.lean) is at least 13, all terms of order four and higher vanish. [HookSevenTerms.lean](HookSevenTerms.lean) uses the following lower bounds with $`X=x-2jr-2d`$.

| Interval for $`x`$ | Orders retained | Remaining nonzero terms |
| --- | --- | --- |
| $`[2r-1,4r]`$ | 0, 1 | Discard the nonnegative pairs. |
| $`[4r,6r]`$ | 0, 1, 2 | Each triple has $`X\le20`$, so its index is at most one. Charge each triple $`-60000000`$. |
| $`[6r,7r-1]`$ | 0 through 3 | none |

For every retained term $`X\ge-22`$. Its contribution is at least $`(-1)^jP(X)-BX^2-E`$. To check the sign of the sum on an interval $`[\ell(r),h(r)]`$, put $`u=h(r)-x`$, $`v=x-\ell(r)`$ and $`z=r-R`$. Then

```math
 (u+v)X=u(\ell(r)-2jr-2d)+v(h(r)-2jr-2d).
```

Subtract one from the bound and multiply by the positive factor $`(u+v)^5`$. [HookSevenGrid.lean](HookSevenGrid.lean) and [HookIntervals.lean](HookIntervals.lean) expand it in the monomials $`u^{5-i}v^iz^j`$. Kernel reduction checks every coefficient is nonnegative in all 45 cases. This covers every length with $`r\ge R`$, including the endpoints.

### Short rows and a separate check

For $`r\lt R`$ outside the displayed exceptions, [HookPacked.lean](HookPacked.lean) evaluates the numerator and the six-factor denominator at $`b=2^{64}`$. Take $`K=\lfloor D/2\rfloor`$. To check strictness, when $`L\ge16`$ subtract $`\sum_{i=2}^K b^i`$ from the integer quotient. Reduce modulo $`b^{K+1}`$. A bit mask checks that each of the first $`K+1`$ digits is below $`2^{48}`$. Restore one to each digit where it was subtracted and check that multiplying back gives the numerator modulo $`b^{K+1}`$.

Multiplication by the six factors gives signed coefficients of magnitude at most $`2^6(2^{48}+1)`$. The seven-factor numerator has coefficients of magnitude at most $`2^7`$. The difference is strictly smaller than $`b`$ in magnitude at each tested index. Reducing successively modulo $`b`$ forces the coefficients to agree. Cancellation recovers the differences of the tableau counts and shows that every difference where one was restored is positive.

[HookSevenSign.lean](HookSevenSign.lean) derives both checks from the same padded diagram and applies the symmetry and hook formula proved above. The theorem `HookAudit.Seven.classification` includes the failure direction and uses the earlier classification for smaller tails.

To locate all ties and drops at $`L\lt16`$, Lean evaluates the scaled differences from the reciprocal tables. There are 5,975 comparisons on 186 shapes. The proof of `HookAudit.Seven.steps` divides by $`Q`$ using the exact product identity. For $`L\ge16`$ it applies `HookAudit.Seven.strict` directly.

Run `python3 -B check_seven.py` in this directory for a [separate finite check](check_seven.py). With $`L\le300`$ it checks 2,369,550 comparisons on 4,461 shapes by cancelling the full hook multiset. It finds exactly the eight exceptions. In the range $`16\le L\le300`$, 2,359,300 comparisons from step two through the midpoint are strict. For all 216 shapes of total size at most 24, recursion by the last corner agrees on every coefficient. This script is independent of the Lean certificates.

## Reproduction

Use Bash, Python 3.12 and a C++17 compiler with OpenMP and 128-bit unsigned integers. Run from this directory. The first command checks the predicted counts, the sporadic tableaux and the small regression cases. The complete expansion takes considerably longer.

```sh
set -euo pipefail
python3 -I -B hook_audit.py
work=$(mktemp -d)
export OMP_NUM_THREADS=4
g++ -std=c++17 -O2 -Wall -Wextra -Werror -fopenmp hook_audit.cpp -o "$work/hook"
{
    "$work/hook" small 1 80
    "$work/hook" aft5 81 599
    "$work/hook" aft7 81 299
    "$work/hook" thin 81 339
} > "$work/hook.log"
python3 -I -B hook_audit.py "$work/hook.log"
```

Each size can run separately. Concatenate the complete outputs. The reader rejects missing or repeated sizes. For comparison with the original programs, also run the [original commands](README.md#source-and-status), then complete the small-size run at the head of [run_checks.sh](run_checks.sh) with the same working directory and shell variable

```sh
for i in {0..15}; do
    build/exact4 fall 1 80 "$i" 16 > "logs/small80_$i.log"
done
python3 check_exceptions.py all 1 80 logs/small80_*.log
python3 -I -B hook_audit.py "$work/hook.log" logs
```

For each exceptional orientation the comparison uses its degree, number of negative differences and up to four indices, the information printed by the original program. It also checks the shape counts, shard numbers and stage totals. The forty sporadic shapes in the new reader were transcribed from the paper independently of the original script.

### Comparison with the proposal

This is a separate replay for the audit. The 50 files under the [pinned directory](https://github.com/1337isnot1337/solved-conjectures/tree/b7b2ab3f564fd2154ff9f88f35c884112f250135/research/bks-tableau-unimodality) had Git tree `70b74ae3cde545a368a6c2c114b31967d17f81cd`. The replay used their original contents with GCC 13.3, four OpenMP threads, MPFR 4.2.1, GMP 6.3.0, Python 3.12.3 and python-flint 0.9.0. To reproduce the checks use the commands above and `python3 check_early.py` for the additional small examples in [EARLY.md](EARLY.md).

The interval and kernel checks, transfer test, both defect cases, medium-aft bounds and both tilt ranges passed. For scheduling, the tilt inputs were split into batches of twelve lines, using the same `xargs` command on each batch. The concatenated argument files agreed byte for byte with `python3 cells.py`. The checker accepted all **993** cells, with smallest reported margin 0.053. The separate long-line, early, middle, band and thin checks also passed.

The 16 small-size runs and the three later ranges gave the same exceptional orientations, degrees, counts of negative differences and reported indices as the expansion above. Exactly two orientations have a fifth negative difference, past the four indices printed by the original program. The full hook expansion and the unbounded integer check give $`1,7,11,13,15`$ for $`(6,6)`$ and $`1,13,17,19,21`$ for $`(7,7)`$.

For a check independent of the execution order of individual sizes, the SHA-256 digest of `LC_ALL=C sort "$work/hook.log"` was `ceb8c5fdb2ec1c46ef8b8b406952a850c560f39f494d45fde5282e50724486d0`. This covers 1,077 lines of counts and 463 lines of negative differences. Recompiling the C++ source at `-O2` on the same setup reproduced the binary used in the full run byte for byte.

This supplement leaves the [maintainer's runs, final proof text and publication decision](https://github.com/1337isnot1337/solved-conjectures/issues/1709#issuecomment-8124707924) separate.

### Optimization check

During development an earlier implementation of modular division gave inconsistent signs under different compiler optimization levels. Those results were discarded. The program here keeps a running total separately for each residue class and passes each array of words by value to the arithmetic functions. At startup it also checks two coefficients in a shape with 50 cells and the positions of both negative differences for $`(4,4)`$, with both word counts. The same examples are checked using Python integers.

As a regression test, builds of this version with GCC 13.3 at `-O2` and `-O3` gave identical output for $`1\le n\le50`$, covering 680,119 orientations, 238,932,212 sign tests and 208 orientations with a descent. To repeat the comparison against the complete run in the order shown above, use

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror -fopenmp hook_audit.cpp -o "$work/optimized"
"$work/optimized" small 1 50 > "$work/optimized.log"
sed '/^small 50 /q' "$work/hook.log" | cmp - "$work/optimized.log"
```

The [sample comparison](hook_samples.py) checks every entry of the computed vectors against an unbounded Python expansion. It includes contributions near the endpoints of the ranges and tests both word counts. For each of 641 inputs, all entries agreed at `-O2`, `-O3` and `-O1` with the undefined behaviour sanitizer and libstdc++ assertions. This covers 290,522 entries per build with GCC 13.3. To repeat it, run

```sh
python3 -I -B hook_samples.py
```

## Lean verification

[HookAudit.lean](HookAudit.lean) proves `HookAudit.sign_test` for the truncated recurrence. It proves uniqueness of a division step on a prefix even with composite modulus, correctness of any interleaving of the specified multiplication and division steps, the signed-residue test, and the equivalence with unimodality. It assumes a symmetric nonnegative integer sequence, the product identity after cancellation, the bound on the sum and a sequence of passes satisfying the modular recurrences. The executable specification in the same file computes the differences for an explicit list of multiply and divide operations. The theorem `HookAudit.dips_empty` starts with the **full** hook identity, positive hook lengths and the multiplicities of the factors up to the midpoint. It justifies the cancellations and removal of larger degrees and removes the assumption about passes for the executable specification. For the shape $`(4,4)`$, `HookAudit.four_by_two` checks the negative indices 1 and 5 by kernel reduction. The lemma `four_by_two_counts` checks the cancelled factors against the two full rows of hooks.

[HookWords.lean](HookWords.lean) proves the carry and borrow identities for a mathematical model of the 128-bit temporaries. For any list of pairs of 64-bit input words, `words_mod` proves that dropping the final carry or borrow gives addition or subtraction modulo the correct power of two. The two word counts used here give twice the stated bounds. These results concern the arithmetic model. They do not certify the compiler or a particular run of the C++ loops.

### From the diagram to the sign check

[HookLimits.lean](HookLimits.lean) derives the required bounds directly from the corner rule. This avoids a formal dependency on the Robinson–Schensted correspondence in the size calculation.

* For a diagram with $`t`$ corners, the rows ending at those corners have distinct positive lengths. Thus $`t(t+1)/2\le n`$. Bound the number of tableaux by $`t`$ times the largest count after any corner deletion. Induction bounds the **square** of the count by $`2^n n!`$. At $`n\le80`$ this is below $`(2^{255})^2`$.
* Keep the first $`b`$ rows, with $`m`$ cells off those rows. For $`b\ge1`$ the number of tableaux is at most $`b^n n^m`$. There are at most $`b`$ corner choices that preserve $`m`$ and at most $`m`$ that reduce it by one. The induction step from $`n`$ to $`n+1`$ uses $`n^m+m n^{m-1}\le(n+1)^m`$ for $`m\ge1`$. When $`m=0`$ only the first type of choice occurs. In the long-row ranges use $`599^{26}\lt 2^{255}`$. In the last range use $`2^{339}339^4\lt 2^{383}`$.

The tableau count bounds the sum of the coefficients on any shifted interval. For each degree up to the midpoint, `schedule` compares the two multiplicities including the extra numerator factor of degree one. It prescribes one operation for each unmatched copy, with the sign determining multiplication or division. Degrees above the largest input factor require no operations. The lemma `schedule_matches` proves the multiplicity equations for this generated list.

The theorem `HookAudit.Limits.audit` applies to each of the four ranges. It takes a partition, a shift, and a product identity for the resulting counts with positive degrees, equal numbers of factors and the indicated degree difference. It derives symmetry, the size bound and the schedule, and proves that unimodality on the normalized interval is equivalent to an empty list of descents. The [determinant proof](#deriving-the-hook-identity) supplies the inputs from the diagram. The resulting theorem `HookAudit.Formula.check` certifies the mathematical sign test on individual partitions.

From the repository's `lean/` directory run

```sh
lake env bash ../research/bks-tableau-unimodality/verify_hook_audit.sh
```

The script restates the results, checks the axioms of 200 public theorems and runs kernel replay on all 34 modules. The enumeration of the four large finite ranges, the execution of the C++ and Python programs and the proposal’s analytic arguments for the infinite ranges are outside these Lean proofs. The direct estimates for five, six and seven cells are part of the Lean proofs.

## Related formalizations

I searched the repository, the pinned Mathlib and external Lean sources for BKS 8.1, tableau major indices and descents, corners, unimodality and the hook formula. [Mathlib at the repository pin](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Combinatorics/Young/SemistandardTableau.lean) has semistandard tableaux. TauCeti has [standard tableau descents](https://github.com/TauCetiProject/TauCeti/blob/38ecd6e11b535a4ee1ec5b05e4ee2c1908dacd99/TauCeti/Combinatorics/Young/StandardTableau/Descent.lean) and the full [`sum_pow_majorIndex_mul_prod_hookLength` theorem](https://github.com/TauCetiProject/TauCeti/blob/38ecd6e11b535a4ee1ec5b05e4ee2c1908dacd99/TauCeti/RingTheory/MvPolynomial/Symmetric/Stable/MajorIndex.lean). See also its [two-row rectangle calculation](https://github.com/TauCetiProject/TauCeti/blob/38ecd6e11b535a4ee1ec5b05e4ee2c1908dacd99/TauCeti/Combinatorics/Young/Rect/Descent.lean) and the [chain construction in PaperLib](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Combinatorics/Young/LatticeChain.lean).

That [TauCeti revision](https://github.com/TauCetiProject/TauCeti/blob/38ecd6e11b535a4ee1ec5b05e4ee2c1908dacd99/lean-toolchain) uses Lean 4.38.0-rc2 and its own tableau library. This calculation uses [the repository's Lean 4.35.0 package](../../lean/lean-toolchain), with no added external dependencies. I found no checked version of the classification or the specific finite sign tests there. The determinant proof derives the hook identity using the same corner recursion as the listed cases. It works with ordinary lists of row lengths and needs the change in the generating function when the next row is varied. The external Lean developments are references. Their code and proofs are not imported here.

## Attribution

The [proposal](CLASSIFICATION.md) and its original programs belong to Cinna Davis's project. As [recorded there](README.md#source-and-status), OpenAI Codex developed the uniform theorem, the rectangle proof and parts of the classification. Claude developed the remaining tilts, spline comparison and finite ranges and wrote the corresponding programs. See the [thin cases](THIN.md) for the authors' earlier results and [Veronica Phan's two-row result](https://hexagonmath.org/2610.00579v1) for the related rectangle question. Clear1nsight used OpenAI Codex for this additional integer calculation and the Lean argument. The [maintainer's verification and publication thread](https://github.com/1337isnot1337/solved-conjectures/issues/1709#issuecomment-8124707924) tracks the overall proposal.
