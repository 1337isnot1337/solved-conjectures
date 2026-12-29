# How long must the next binary block be to keep the first power basis?

Let $`\alpha`$ be a nonzero algebraic integer of degree $`d`$ that is not a root of unity. Keep **all** $`2^d`$ binary words on $`1,\alpha,\ldots,\alpha^{d-1}`$. For $`1\le\ell\le d`$, let $`L_\ell`$ be the largest number of words on the next $`\ell`$ consecutive powers whose translates of that first cube are pairwise disjoint. The sharp universal threshold for a second choice is half the degree. Quantitatively,
```math
       \log L_\ell\ge (2\ell-d)_+/1575.                              \tag{1}
```
In every even degree there is an example with $`L_\ell=2^{(\ell-d/2)_+}`$ for **all** $`\ell\le d`$. For units of sufficiently small $`H=\log M(\alpha)`$, there is an absolute $`C`$ such that
```math
       \log L_\ell\ge (\ell-CdH)_+/1400 .                            \tag{2}
```
In particular, a second block of any length $`2CdH\le\ell\le d`$ supplies at least $`e^{\ell/2800}`$ choices while keeping every choice in the first block.

## Which late powers use disjoint sets of early coordinates?

Use the first $`d`$ powers as an integer basis of $`\mathbb Z[\alpha]`$. Let $`B`$ be the $`d\times\ell`$ matrix of the next powers, and call a column signed if its entries belong to $`E=\{-1,0,1\}`$. Find a largest set of signed columns of $`B`$ with pairwise disjoint coordinate supports. Let $`a`$ be the number of omitted columns. Then
```math
                 e^{a/1400}\le L_\ell\le 2^a.                        \tag{3}
```
Thus along sequences with growing $`\ell`$, the number of disjoint translates is subexponential in $`\ell`$ exactly when all but $`o(\ell)`$ late powers have disjoint signed representations in the early basis. For the upper bound in (3), partition the late words according to their bits on the omitted columns. Any two words in one part differ by a vector in $`E^d`$, the difference set of the first cube.

For the lower bound let $`F`$ range over integral $`d\times\ell`$ matrices whose rows contain at most one nonzero entry, equal to $`1`$ or $`-1`$. Different rows may copy the same input coordinate. Set $`k=\min_F \mathop{\mathrm{rank}}_{\mathbb Q}(B-F)`$. Keeping the chosen disjoint columns and setting every other column to zero gives $`k\le a`$. The key bound in the other direction is
```math
                 k>a/8\quad\text{if }a>0.                            \tag{4}
```

Fix a minimizing matrix $`F`$. Write $`g`$ for the number of indices $`i=0,\ldots,\ell-1`$ where $`B_i\ne F_i`$, so $`g\ge a`$. Associate to each such column the signed Laurent polynomial $`f_i(T)=\sum_{j=0}^{d-1} F_{ji}T^{j-i}`$. For any one pattern $`f_i=f`$, the residual columns represent $`\alpha^i(\alpha^d-f(\alpha))`$. The common factor is nonzero and the powers are linearly independent, so a pattern class has at most $`k`$ members.

Let $`A`$ be multiplication by $`\alpha`$. For each $`h\ge1`$ retain the differing indices $`i`$ with $`i+h<\ell`$ and no occupied entry of $`F_i`$ in the last $`h`$ output positions. At least $`g-2h`$ remain, since the supports of the columns of $`F`$ are disjoint. On them $`A^hF_i`$ is the ordinary coefficient shift and $`A^hB_i=B_{i+h}`$. The matrix with columns $`A^hF_i-F_{i+h}`$ therefore has rank at most $`2k`$, and each row has at most two nonzero entries. The union of the supports of any row basis covers every nonzero column. Thus at most $`4k`$ columns can be nonzero. At least $`(g-2h-4k)_+`$ pairs $`i,i+h`$ have identical patterns. Equality also forces $`i+h`$ to be a differing index because $`f_i(\alpha)\ne\alpha^d`$.

Across all distances $`h`$ there are at most $`g(k-1)/2`$ same-class pairs. If $`g>0`$ and $`k\le g/8`$, summing with $`v=g-4k`$ gives $`(v^2-2v)/4\le\sum_{h\ge1}(v-2h)_+\le g(k-1)/2`$. Consequently $`(g-8k)(g-2k)+8k\le0`$, a contradiction. This proves $`k>g/8`$ whenever $`g>0`$. The shift argument extends the square power-basis bound to these rectangular matrices. [Two consecutive power bases](a-strict-collision-bound-for-two-consecutive-power-bases.md#rank-distance-of-a-multiplication-matrix)

## A probability bound for rectangular integer matrices

For any integral $`d\times\ell`$ matrix $`B`$ with the same definition of $`k`$, independent fair late words $`Y,Y'\in\{0,1\}^\ell`$ satisfy
```math
             p:=\Pr\big(B(Y-Y')\in E^d\big)\le e^{-k/175}.           \tag{5}
```
Here is the rectangular adaptation of the two-cube argument. Let $`r`$ be the largest number of rows admitting two disjoint sets of $`r`$ pivot columns on the same rows modulo five. Using those rows, subtract row combinations separately to clear one or the other set of pivots in every other row. Outside the $`2r`$ pivot columns, two distinct nonzero residual positions, one in each version, would enlarge both minors. Choose the residual version with at most one nonzero remaining entry. Zero the pivot columns and the pivot rows. The resulting matrix $`M`$ has at most one nonzero per row, and $`\mathop{\mathrm{rank}}_{\mathbb F_5}(\bar B-M)\le3r`$ since the correction has rank at most $`r`$ off the pivot columns. [Two-cube pivot argument](rank-distance-and-the-largest-fiber-of-two-binary-cubes.md#two-disjoint-sets-of-pivot-columns)

Set $`V=Y-Y'`$, whose coordinate masses are $`1/4,1/2,1/4`$. On the selected rows the sum of the squared output probabilities modulo five is at most $`(70/256)^r`$. Indeed Fourier inversion for the collision probability and Cauchy–Schwarz on the two column bases use the fourth Fourier moment of one digit. This is $`4^{-4}\binom84=70/256`$ since a sum of four signed differences lies in $`[-4,4]`$. Cauchy–Schwarz on the $`3^r`$ ternary targets gives $`p\le(210/256)^{r/2}`$.

Now fix $`e=(\bar B-M)V`$, which has at most $`5^{3r}`$ possible values. A nonzero coefficient of $`M`$ gives a map $`v\mapsto uv+e_i`$ at its input coordinate. This maps all of $`E`$ into $`E`$ modulo five exactly for $`u=\pm1,e_i=0`$. Summing the three images first forces $`3e_i=0`$, and the two endpoints then give the sign. Let $`b`$ count the **distinct input coordinates** with at least one map failing this condition. Each such coordinate loses at least one possible digit, so the total probability of their viable assignments is at most $`(3/4)^b`$. For each assignment, all output rows using one of these sites, and also the zero rows of $`M`$, have at most one allowable integer output, by reduction modulo five. On all other rows the output must equal a signed copy of the input. Use those signs, and zeros on the fixed-output rows, to obtain an allowed matrix $`F`$. On the slice all successful words satisfy a prescribed affine system with matrix $`B-F`$. After fixing the $`b`$ inputs its rank is at least $`(k-b)_+`$. Forget the offset constraint and use the independent digit masses on the remaining variables. Fixing the free coordinates makes the pivot variables unique, costing at most $`2^{-(k-b)_+}`$. Thus
```math
       p\le \sum_e (3/4)^{b(e)}2^{-(k-b(e))_+}\le5^{3r}(3/4)^k
```
after summing over the slices. Eliminating $`r`$ using the first bound proves (5), since $`[1+6\log5/\log(256/210)]/\log(4/3)<175`$.

Join distinct late words when their first-cube translates intersect. In this graph the average degree plus one is $`2^\ell p`$. A random ordering and selection of each vertex preceding all its neighbors gives an independent set of size at least $`1/p`$ by Jensen's inequality. Equations (4) and (5) now give (3).

## The size of the extra alphabet near measure one

No exact column of $`F`$ can be zero or a single signed entry, since $`\alpha^{d+i}=\pm\alpha^j`$ with $`j<d`$ would imply torsion. At most $`k`$ columns of $`F`$ are zero, because the corresponding columns of $`B-F`$ are independent. Counting occupied rows gives $`d\ge2(\ell-g)+g-k`$. If $`2\ell>d`$ there must be a differing column, since exact columns alone would require $`2\ell`$ rows. Thus $`9k>2\ell-d`$, proving (1).

For a unit with small $`H`$, each exact column gives the nonzero signed relation $`T^{d+i}-\sum_j F_{ji}T^j`$ of exponent width less than $`2d`$. The bounded-relative-width inequality gives coefficient length at least $`c_0/H`$ with absolute $`c_0>0`$. Exact signed columns therefore need at least $`c_0/H-1`$ distinct early coordinates each. At most $`CdH`$ of them can have disjoint supports, for an absolute $`C`$ and all sufficiently small $`H`$. Substitute $`a\ge\ell-CdH`$ in (3) to obtain (2). [How many signs a relation of bounded relative width must use, equation (1)](how-many-signs-a-relation-of-bounded-relative-width-must-use.md)

## Exact criterion for a single translate

Let $`P(T)`$ be the monic minimal polynomial, and let the exponent set of its nonzero coefficients include both $`0`$ and $`d`$. If any coefficient has absolute value greater than one, $`L_\ell\ge2`$ for every positive $`\ell`$. Otherwise let $`s`$ be the least gap between successive exponents in that set. Then
```math
                         L_\ell=1\quad\Longleftrightarrow\quad \ell\le s.    \tag{6}
```
Indeed $`L_\ell=1`$ means $`Bv\in E^d`$ for every $`v\in E^\ell`$, as every such $`v`$ is a difference of two binary words. This is equivalent to each integer row of $`B`$ having sum of absolute values at most one. In particular, the first column, the coefficients of $`Q=T^d-P`$, must be signed.

Write $`b=\deg Q`$ and $`h=d-b`$. The first $`h`$ columns are literal shifts of $`Q`$ with no reduction. If $`h<\ell`$, the next column is the reduction of $`T^hQ`$. Its top term is replaced by $`[T^b]Q\cdot Q`$, while all other terms have positive exponent. Its constant coefficient is nonzero, reusing a row occupied by the first column. Thus $`L_\ell=1`$ requires $`\ell\le h`$. Within that range the literal shifts have disjoint supports exactly when the gaps among the exponents of $`Q`$ are all at least $`\ell`$. Including the final gap $`h`$ proves (6). In particular, the longest initial range with $`L_\ell=1`$ is $`o(d)`$ along any sequence tending to Mahler measure one. Qualitatively this also follows directly from (6): the number of nonzero coefficients of $`P`$ tends to infinity by Dobrowolski's fixed-sparsity bound, and their gaps sum to $`d`$. [Dobrowolski, *Mahler's measure of a polynomial in function of the number of its coefficients*](https://doi.org/10.4153/CMB-1991-030-5)

For $`d=2n`$, (6) allows $`L_n=1`$ only for a signed trinomial with support $`\{0,n,2n\}`$. A signed binomial with nonzero constant has only roots of unity. In $`P(T)=T^{2n}-uT^n-v`$, with $`u,v\in\{-1,1\}`$, the case $`v=-1`$ also has only roots of unity. For $`v=1`$, both trinomials are irreducible and have measure $`\varphi=(1+\sqrt5)/2`$. To see this, let $`\theta`$ satisfy $`\theta^2-u\theta-1=0`$ and choose the real embedding with $`|\theta|=\varphi`$. If $`\alpha^n=\theta`$ and $`e=[\mathbb Q(\alpha):\mathbb Q(\theta)]<n`$, the absolute value of the relative norm of $`\alpha`$ is $`\varphi^{e/n}\in(1,\varphi)`$. This is impossible for a real quadratic unit: after making it positive, its trace is either $`y+y^{-1}\in(2,\sqrt5)`$ or $`y-y^{-1}\in(0,1)`$. Thus the degree is $`2n`$; the $`n`$ roots above the expanding conjugate have product of moduli $`\varphi`$.

In this family the first $`n`$ late columns are $`\alpha^i(1+u\theta)`$, $`0\le i<n`$, with disjoint supports. The next $`n`$ late columns are $`\alpha^i(u+2\theta)`$. Any nonzero difference using just these last columns has a coefficient of magnitude two on a private early coordinate, so all of these choices are independent alongside the full first cube. Conversely, fixing these last bits leaves late words whose differences lie in $`E^d`$. This proves $`L_\ell=2^{(\ell-n)_+}`$ at every width through $`2n`$.

All these statements about actual alphabets transfer to a root modulo a rational prime whenever the first $`d+\ell`$ powers have the same binary word partition. For example, $`p>(d+\ell)^d M(\alpha)^{d+\ell-1}`$ suffices by taking the nonzero integer norm of each native signed difference.
