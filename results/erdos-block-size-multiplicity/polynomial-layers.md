# Rigidity for blocks on polynomial graphs

**Partial theorem for [Erdős 734](https://www.erdosproblems.com/734), 12 December 2026.** [Issue 780](https://github.com/1337isnot1337/solved-conjectures/issues/780) asks for a design on every sufficiently large number $`v`$ of points, with every pair covered exactly once by proper blocks and at most $`O(\sqrt v)`$ blocks of each size. We show why using several different coordinate systems for affine lines and taking arbitrary pieces of their lines can still force a size of **linear multiplicity**. The general problem remains open.

## Statement

Fix $`\alpha,B>0`$ and positive integers $`k,D`$, with $`D\ge2`$. Let $`F`$ be a finite field of order $`q`$ and characteristic $`p`$. Take $`X\subseteq F`$ of size $`m\ge\alpha q`$. The points are $`X\times F`$, with first coordinate specifying the row. In layer $`i`$ the curves are
```math
 L_{i,t,z}=\{(x,f_i(x)+tx+z): x\in X\},\qquad t,z\in F,
```
where $`f_1,\ldots,f_k\in F[x]`$ have degree at most $`D`$. They may depend on the field. Combine identical layers, so every difference $`f_i-f_j`$ for distinct layers has degree at least two. The curves of each layer form a transversal design, and any two distinct curves meet in at most $`D`$ points for $`m>D`$.

Consider a partition of the pairs in distinct rows into at most $`Bq^2`$ cliques of size at least two. Each clique, called a block, must be contained in some curve. A block may be an arbitrary subset of that curve, and one curve may contribute several blocks. The within-row pairs are separate and may be covered arbitrarily within their rows.

**Theorem.** The following bounds are uniform for fixed $`\alpha,B,k,D`$.

1. For sufficiently large characteristic $`p`$, there is a single layer in which at least $`q^2-O(q)`$ curves occur as whole blocks.
2. For quadratics $`f_i(x)=a_i x^2`$, the bound of $`q^2-O(q)`$ whole curves holds for sufficiently large $`q`$ in **every characteristic** if the partition is invariant under all translations of the second coordinate. Here the curves can come from different layers. They belong to a transversal design formed by taking all vertical translates of each of $`q`$ choices of $`(i,t)`$.

Thus in both cases at least $`q^2-O(q)`$ blocks have size $`m`$. In particular neither model can realize the conjectured multiplicity even if the bound on the number of blocks is dropped. Indeed $`O(\sqrt v)`$ multiplicity implies $`O(v)`$ blocks by summing over sizes up to $`\lceil\sqrt v\rceil`$ and counting pairs in the larger blocks, and here $`v=mq`$.

The two conclusions differ in their hypotheses. In part 1 no translation invariance is needed. In part 2 a fixed small characteristic is allowed, and an additive subgroup of bounded index can enter the choice of layers.

## 1. A small excess in the number of blocks through a point

Assign every block to one containing curve. In part 2 do so by translation orbits, choosing a curve once per orbit and translating it. This is possible because every block meets each row at most once and hence has trivial translation stabilizer. Rank the assigned blocks on a curve by decreasing size, breaking ties arbitrarily, and in part 2 use the same ranking on translates.

Let $`b(u)`$ count the assigned blocks through $`u`$, always excluding within-row blocks. We first prove
```math
 b(u)\ge q,\qquad \sum_{u}(b(u)-q)=o(q^3).                         \qquad (1)
```
The lower bound comes from covering the pairs from $`u`$ to one other row. The limit for part 1 is as $`p\to\infty`$, and for part 2 as $`q\to\infty`$.

At $`u=(x,b)`$ and a formal slope $`r\in F`$, the tangent curve in layer $`i`$ is the unique curve through $`u`$ with parameter $`t=r-f_i'(x)`$. Mark the pair of indices $`(i,j)`$ at $`(x,b,r)`$ when the block of rank $`j`$ on that curve contains $`u`$. Absent ranks and rows outside $`X`$ give no marks. As $`r`$ varies each block through $`u`$ contributes once. We show that, for any two distinct fixed index pairs, the set $`A`$ of triples carrying both marks has size $`o(q^3)`$.

### The collision

For an increment $`d`$ write
```math
 h_i(x,d)=\frac{f_i(x+d)-f_i(x)}{d}
```
as a polynomial, with the value $`f_i'(x)`$ at zero. Define
```math
 \begin{aligned}
 U_i(d)(x,b,r)&=(x,b,r+f_i'(x)-h_i(x,d)),\\ V_i(d)(x,b,r)&=(x+d,b+rd,r+f_i'(x+d)-h_i(x,d)).
 \end{aligned}
```
For $`d\ne0`$, the two transformed triples refer in layer $`i`$ to the **same** curve. It has parameter $`r-h_i(x,d)`$ and passes through $`(x,b)`$ and $`(x+d,b+rd)`$. Consequently if the two marks use layers $`i,i'`$, no triple can have all four images by $`U_i,V_i,U_{i'},V_{i'}`$ in $`A`$ for any nonzero $`d`$. The two points would belong together to two different blocks. This includes two different ranks in one layer, and it uses that a block receives only one assignment.

### Large characteristic

We use [Leibman's nilpotent multiple recurrence theorem, Theorem NM′, p. 2](https://people.math.osu.edu/leibman.1/papers/nsz.pdf#page=2), also [Zorin-Kranich, Theorem 1.1](https://arxiv.org/pdf/1206.0287v4#page=1). For a fixed finite list of words in powers of measure-preserving transformations generating a nilpotent group, with integer polynomial exponents vanishing at zero, a set of positive measure has simultaneous returns of positive measure at a positive integer. Include the identity word when the initial point is required to lie in the set.

For clarity, the positive integer can be bounded in terms of the words, a fixed nilpotency class bound and a positive lower bound for the measure, uniformly over finite actions. Otherwise take a sequence of examples missing all returns up to successively larger integers. Regard the actions as actions of the same free nilpotent group on the specified generators of the bounded class. For a uniform point $`v`$ record the configuration $`g\mapsto 1_A(gv)`$ on that countable group. Its law on the compact binary shift is invariant under the shifts $`\omega(g)\mapsto\omega(gh)`$ induced by $`v\mapsto hv`$. Take a weakly convergent subsequence. The identity cylinder has positive limiting measure, and all finite simultaneous return events are clopen cylinders. Every positive integer therefore has zero intersection measure for the indicated words in the limit, contradicting the theorem.

The transformations above meet these hypotheses for $`d=n\cdot1_F`$. On the list of coordinates
```math
 1,x,x^2,\ldots,x^D,r,b
```
the substitutions are unitriangular, so the class is bounded in terms of $`D`$. More explicitly, perform the change $`b\mapsto b+nr`$ for $`V_i`$ first, then the additions to $`r`$, and finally $`x\mapsto x+n`$ for $`V_i`$. Each addition to $`r`$ is a sum of terms $`c x^a n^\ell`$ with $`\ell\ge1`$, hence a product of powers of fixed shears $`r\mapsto r+cx^a`$ with exponents $`n^\ell`$. Zero coefficients can give identity generators. This uses a fixed word pattern even as the coefficients vary. The generators themselves act by unitriangular matrices on the listed coordinates.

If $`|A|\ge\eta q^3`$ for fixed $`\eta>0`$, the uniform return integer is smaller than $`p`$ for sufficiently large $`p`$. It yields a nonzero increment, contradicting the collision. This proves the claimed density limit.

### All characteristics with translation invariance and quadratics

In this case marks do not depend on $`b`$. Drop that coordinate. The two maps become translations by
```math
 (0,-a_i d),\qquad (d,a_i d).
```
All four shifts are additive functions $`g_j(d)`$ of $`d`$ with values in $`F^2`$. If the projected set of double marks has density at least $`\eta>0`$, use the [density Hales–Jewett theorem, Theorem 1.4](https://arxiv.org/pdf/0910.3926#page=2) with four letters and density $`\eta`$. Fix a sufficient word length $`N`$. For $`q>2^N`$ choose $`d_1,\ldots,d_N`$ in $`F`$ with no nonempty subset summing to zero. Indeed independent uniform choices fail with probability at most $`(2^N-1)/q`$.

Map a word $`w`$ to $`v+\sum_{\ell=1}^N g_{w_\ell}(d_\ell)`$. Averaging over $`v\in F^2`$ gives a choice for which at least an $`\eta`$ fraction of words map to double marks. A combinatorial line maps to the four required translations of one point, with nonzero increment equal to the sum on its wildcard positions. The collision again rules this out.

### Removing the rank cutoff

For fixed $`J`$ the total number of marks with rank at most $`J`$ is at most $`mq^2+o(q^3)`$, since at an occupied triple each mark after the first costs at least one pair of marks. If $`s`$ is the size of a block of rank greater than $`J`$, at least $`J`$ blocks on its curve have size at least $`s`$. No pair is repeated there, so $`Js(s-1)\le m(m-1)`$. Thus the remaining marks total at most $`Bq^2(1+m/\sqrt J)`$. Let $`J`$ tend to infinity after the field limit to obtain (1).

## 2. Periodicity from projections to the other rows

Call $`u=(x,b)`$ typical when $`b(u)-q=o(q)`$, using a uniform threshold tending to zero after division by $`q`$ that leaves all but $`o(q^2)`$ points typical. Such a threshold exists by (1), for example the square root of the normalized sum in (1), increased by $`1/q`$.

At a typical point let $`A_i(t)`$ indicate that at least one assigned block of layer $`i`$ and parameter $`t`$ contains it. Write $`Y=X\setminus\{x\}`$ and
```math
 s_i(y)=\frac{f_i(y)-f_i(x)}{y-x}.
```
Each $`y\in Y`$ has a partner for each secant slope $`r`$, namely $`(y,b+r(y-x))`$. Hence
```math
 N_y(r)=\sum_i A_i(r-s_i(y))\ge1,\qquad
 q\le\sum_{i,t} A_i(t)\le q+o(q).
```
This uses full rows. Counting indicators instead of blocks loses at most $`o(q)`$ incidences at the typical point. In particular $`\sum_r(N_y(r)-1)^2=o(q)`$ uniformly in $`y`$, since $`N_y\le k`$.

We prove that the $`A_i`$ together differ in $`o(q)`$ places from indicators periodic under one additive subgroup $`H\le F`$ of bounded index. Use normalized Fourier coefficients $`\widehat A(\chi)=q^{-1}\sum_t A(t)\overline{\chi(t)}`$. For a nontrivial additive character $`\chi`$, the coefficient of $`N_y-1`$ is
```math
 \sum_i \overline{\chi(s_i(y))}\widehat A_i(\chi).
```
Call a character exceptional if it is trivial or for some $`i\ne j`$
```math
 \left|\frac1{|Y|}\sum_{y\in Y}\chi(s_i(y)-s_j(y))\right|>1/(2k).
```
There are only boundedly many exceptional characters. For each pair the polynomial $`s_i-s_j`$ in $`y`$ has degree between one and $`D-1`$. By character orthogonality, the sum of the squared averages over all characters is at most $`q(D-1)/|Y|`$.

For a nonexceptional character the average squared modulus of the displayed Fourier coefficient over $`y`$ is at least $`\frac12\sum_i|\widehat A_i(\chi)|^2`$, by bounding the cross terms. Parseval therefore gives total squared Fourier mass $`o(1)`$ off the exceptional set, summed over $`i`$.

Let $`R`$ be the number of exceptional characters and $`g_i`$ the Fourier sums restricted to them. Outside $`o(q)`$ arguments, all $`g_i`$ are within $`1/4`$ of their indicators. The symmetric set
```math
 U=\{h:|\chi(h)-1|\le1/(4R)\ \text{for all exceptional }\chi\}
```
has density bounded below. Partition each unit circle into a bounded number of arcs of the specified diameter and subtract one member from a largest common cell. For $`h\in U`$ the change of each $`g_i`$ under translation by $`h`$ has modulus at most $`1/4`$. Thus $`A_i(t+h)=A_i(t)`$ unless at least one argument is exceptional for the approximation.

The group $`H`$ generated by $`U`$ has bounded index, and each of its elements is the sum of boundedly many members of $`U`$. On a shortest path in the Cayley graph the translates of $`U`$ centered at every third vertex are disjoint. This is the [bounded-diameter argument](https://github.com/1337isnot1337/solved-conjectures/blob/8aa4732990ec46a0b1c9796d54e6ee5c39462c43/research/erdos-block-size-multiplicity/translate-obstruction.md) for dense generating sets. It follows that every translation in $`H`$ changes at most $`o(q)`$ values. Average over $`H`$ and take a majority on each coset. This gives the promised periodic indicators $`B_i`$, since the minority fraction on a coset is at most the probability that two independent values there differ. All bounds are uniform in the typical point.

## 3. Recovering the full curves

**Large characteristic.** A proper additive subgroup has index at least $`p`$, so $`H=F`$ for sufficiently large $`p`$. Exactly one $`B_i`$ is constantly one, by the sum of the indicators. Thus each typical point lies on only $`o(q)`$ blocks assigned to the other layers, including any excess from repeated parameters. By pigeonholing, some one layer satisfies this assertion at $`\alpha q^2/(2k)`$ or more points. Apply the [transversal stability theorem](template-rigidity.md) to its curves. Blocks assigned to other layers meet each of these curves in at most $`D`$ points. This proves part 1.

**Translation invariant quadratics.** Fix one typical point and take
```math
 T=\{(i,t): B_i(t)=1\}
```
from that point. Its size is $`q+o(q)`$ and is divisible by $`|H|\gg q`$, so it is exactly $`q`$. An orbit of blocks is specified by its assigned layer, parameter and rank. Each row in its domain sees exactly one block of this orbit at each point in the row. Any two different rows share exactly $`q`$ orbits. Indeed every shared orbit supplies one partner in the second row for a fixed point in the first and all $`q`$ partners occur once.

The fixed typical row belongs to $`q+o(q)`$ orbits, of which only $`o(q)`$ lie outside $`T`$, and all but $`o(q)`$ have distinct layer and parameter. Every other row therefore contains copies of all but $`o(q)`$ of those same orbit indices. In particular each pair of rows shares orbits on at least $`q-o(q)`$ distinct members of $`T`$. Their secant slopes are distinct by unique coverage. For any pair $`x,y`$, the multiplicities in the image of
```math
 T\longrightarrow F,\qquad (i,t)\longmapsto t+a_i(x+y)
```
are $`H`$-periodic. An omitted value would omit a coset of size $`\gg q`$. Hence the map is onto and therefore bijective.

Taking the $`q`$ translates for every member of $`T`$ now gives a transversal design. At every typical point all but $`o(q)`$ of its assigned blocks use these curves, by the shared orbits and (1). Every remaining curve intersects each chosen curve in at most two points. The [same stability theorem](template-rigidity.md) proves part 2.

## Scope and verification

The proof does not put arbitrary designs in these coordinates. Allowing an unbounded number of layers, allowing arbitrary label functions of the layer parameter, and removing full rows can all change the argument. In particular the parameter in Bado's trace construction occurs cubically in a coefficient. The statement above assumes the parameter enters linearly in $`tx`$. See the [source and proof audit](polynomial-audit.md). No Lean verification.
