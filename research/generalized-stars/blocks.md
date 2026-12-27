# Taking all r-subsets of polynomial graphs

For [generalized stars](README.md) with positive degrees write
$`L_i=\sum_{j=i+1}^r\prod_{u=i}^{j-1}d_u`$ for the number of descendants below a prefix of size $`i`$.
We apply the [exact descendant count](direct.md#a-direct-construction-using-all-the-descendants)
to a classical block construction. This gives a finite lower bound and, for certain
parameters, the exact maximum under a restriction on the links.

For a forbidden sunflower, [Frankl and Füredi](https://doi.org/10.1016/0097-3165(87)90016-1) proposed
taking all $`r`$-subsets of each block of a Steiner system.
[Bradač, Bucić and Sudakov, p. 971](https://people.math.ethz.ch/~sudakovb/sunflowers-turan-number.pdf#page=11)
describe this example and use a related construction for growing numbers of petals in
[Lemma 11](https://people.math.ethz.ch/~sudakovb/sunflowers-turan-number.pdf#page=12).
For $`m`$ petals with kernel size $`i`$, the block size there is
$`i+(r-i)m-1=i+L_i-1`$ when $`d_i=m`$ is the only split.
[Bucić, Draganić, Sudakov and Tran, Lemma 3.4](https://arxiv.org/pdf/2011.12944v2#page=7)
also use bounded pair supports by taking four-cliques in edge-disjoint graphs.
Here $`L_i`$ can count several levels of branching. We use the
[polynomial evaluation code](SuffixCode.lean) of [Reed–Solomon type](https://doi.org/10.1137/0108018)
to give explicit blocks for a range of growing parameters.

## A finite construction and its counting bound

Say an $`r`$-uniform family has **link supports of size at most $`t`$ at level $`i`$**
if for every $`i`$-set $`P`$, the union of $`e\setminus P`$ over edges $`e`$
containing $`P`$ has at most $`t`$ vertices. A copy of the star would put all
$`L_i`$ descendants of an $`i`$-vertex prefix in its link support. Thus $`t\lt L_i`$
rules out a copy. Each $`P`$ is contained in at most $`\binom t{r-i}`$ edges,
so counting incidences gives
```math
 |E|\binom ri\le\binom ni\binom t{r-i}.
```
This upper bound assumes the link restriction. Star avoidance alone need not imply it.
For $`r\ge i+2`$, [equality forces a Steiner system](link-equality.md), and the incidence deficit bounds the number of edges outside a block packing. A [rounded bound](rounded.md) is sharp one vertex below a design and, for clique size strictly below block size, recovers every optimizer there.

Take $`1\le i\lt r\le k\le q`$ with $`q`$ a prime power, $`kq\le n`$ and $`k-i\lt L_i`$. Then
```math
 E_r(n,d)\ge\left(q^i+\mathbf{1}_{i\ge2}k\right)\binom kr.
```
Use $`k`$ different field elements as first coordinates. For each polynomial of degree
below $`i`$ over $`\mathbb F_q`$, take its graph on these coordinates as a block.
If $`i\ge2`$, also take one block of $`k`$ vertices inside each vertical class.
Two different blocks meet in fewer than $`i`$ vertices by interpolation and the fact
that a graph meets each class just once. Each $`i`$-set is therefore contained in
at most one block. Taking all $`r`$-subsets inside each block gives the displayed
edge count without repetition and link supports of size at most $`k-i`$.

For $`n=kq`$ the fraction of the counting bound with $`t=k-i`$ attained by this
construction is at least
```math
 \frac{q^i\binom ki}{\binom{kq}i}
 =\prod_{j=0}^{i-1}\frac{1-j/k}{1-j/(kq)}
 \ge 1-\frac{i(i-1)}{2k}.
```
Here we used $`\binom kr\binom ri=\binom ki\binom{k-i}{r-i}`$ and
$`\prod_j(1-x_j)\ge1-\sum_j x_j`$ for $`0\le x_j\le1`$.
Thus the construction is asymptotically optimal under the support constraint
when $`i^2/k\to0`$. For $`i=2`$ and $`k=q`$, the ordinary affine plane gives
**exact equality**. Every pair lies on a unique line, including pairs in a vertical class.

For example let $`r=4`$, $`d=(2,2,2)`$, $`q=k=7`$ and $`n=49`$. The forbidden
tree has 15 vertices, and $`L_2=6`$. All 56 lines give $`56\binom74=1960`$ edges,
the exact maximum with pair link supports of size at most five.
Even allowing the maximum possible code size, the earlier direct tagged
construction gives at most 768, 576 or 1728 edges at prefix lengths one,
two or three respectively. The unrestricted extremal number is larger.
Disjoint complete 4-graphs on 14, 14, 14 and 7 vertices give
$`3\binom{14}4+\binom74=3038`$ edges and avoid this star because its edges share
the root and a single component would have to hold all 15 vertices.

## Comparison with the direct tagged construction

Let $`r\ge5`$ and take any prime power $`q\ge r^2`$. Put
```math
 n=q^2,\qquad i=r-2,\qquad d_{r-2}=a=\left\lceil\frac{q-r+3}{3}\right\rceil,\qquad d_{r-1}=2
```
and all earlier degrees one. Now $`q-r+3\le L_i=3a\le q-r+5\le q`$.
The tree has $`i+3a`$ vertices, between $`q+1`$ and $`q+3`$.
With $`k=q`$ the construction therefore gives at least $`q^{r-2}\binom qr`$ edges.
Both splits matter. Replacing either branching degree by one gives a sunflower
contained in a single block, since $`i+2a\le(2q+r+4)/3\le q`$ and $`r+1\le q`$.

At any prefix length $`1\le j\lt r`$ the [direct tagged construction](direct.md#a-direct-construction-using-all-the-descendants)
with parameters $`p,T`$ requires $`rpT\le n`$ and $`(r-j)T\lt L_j`$. Fixing any
$`j`$ coordinates determines the codeword, so there are at most $`p^j`$ words.
With $`h=r-j`$ its edge count is at most
```math
 p^j T^r=(pT)^j T^h
 \le (q^2/r)^j \left(\frac{L_j-1}{h}\right)^h
 \le \frac{q^{2r-2}}{4r^{r-2}}.
```
Indeed, for $`h=1`$ we have $`L_j=2`$ and $`4/r\le1`$. For $`h=2`$ use
$`L_j-1\le q`$. For $`h\ge3`$ use $`L_j=3a+h-2\le q+2\le 2q`$, giving a ratio to the
last bound of at most $`4(2/h)^h(r/q)^{h-2}\le32/(27r)\le1`$.

The product inequality above and $`q\ge r^2`$ give $`\binom qr\ge q^r/(2r!)`$.
The resulting gain over **every single choice of parameters in the tagged
construction** is at least
```math
 G_r=\frac{2r^{r-2}}{r!}.
```
This grows exponentially in $`r`$, since
$`G_{r+1}/G_r=(1+1/r)^{r-2}\ge1+(r-2)/r\ge8/5`$.
The comparison concerns finite constants. It gives no improvement in the
exponent of $`n`$ for fixed $`r`$.

## Verification

[Lean](StarBlocks.lean) verifies the support bound, block construction and
exact plane comparison for a supplied finite field. The asymptotic and
parameter comparisons are written arguments. Running [`python3 blocks_check.py`](blocks_check.py)
checks four explicit families by enumerating edges and links, verifies the
49-vertex counts and tests the parameter comparison for $`5\le r\le16`$.
