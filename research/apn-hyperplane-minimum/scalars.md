# A sharp asymptotic minimum under scalar symmetry

This is a partial result on [Mihaila and Thornburgh, Open Problem 8.2](https://arxiv.org/pdf/2509.02280v3#page=27). The bound applies to every offset in the stated class. Neither a three-to-one condition nor a specific Walsh spectrum is imposed.

## Theorem

Let $`n`$ be even, $`Q=2^n`$, $`T=(Q-1)/3`$. Let $`F:V\to Y`$ be plateaued APN between binary spaces of dimension $`n`$. Assume $`V`$ is a vector space over $`K=\mathbb F_q`$, where $`q=2^k`$, and the binary degree of $`F`$ is at most $`d`$ with $`2\le d\lt k`$. Assume that for each $`a\in K^\times`$ there are an invertible binary linear map $`L_a:Y\to Y`$ and a binary affine map $`A_a:V\to Y`$ with

```math
 F(ax)=L_a F(x)+A_a(x).
```

For $`t\ne0`$ let $`\mu_t`$ count unordered triples of distinct graph points summing to $`(x,F(x)+t)`$. It is independent of $`x`$. Write $`h_t`$ for the binary dimension of the span of the $`L_at`$. Define

```math
 \epsilon_t=\min\left(1,\left((d-1)2^{-\lceil k^2/(d(d-1)h_t)\rceil}\right)^{1/2^{d-1}}\right).
```

Then

```math
 \mu_t\ \ge\ T\max\left\{\frac{2^{k-d}-1}{q-1},\ \frac{q-2-q\epsilon_t}{2(q-1)}\right\}.
```

In particular the first bound gives $`(Q-1)/21`$ for quadratic maps and $`k\ge3`$. For fixed $`d`$ as $`k^2/n\to\infty`$,

```math
 \min_{t\ne0}\mu_t=(1+o(1))Q/6.
```

This includes every fixed extension dimension $`n/k`$. The matching upper bound is the mean. The Hamming distance from $`F`$ to every distinct APN map is at least one plus this minimum by [Mihaila and Thornburgh, Lemma 3.1](https://arxiv.org/pdf/2509.02280v3). No symmetry is required of the other map.

For example, a quadratic map on $`K^s`$ with coordinates that are sums of terms $`c_{ij}x_i^{2^u}x_j^{2^v}`$, with a fixed pair $`u,v`$ per output coordinate, has the required symmetry. Each output coordinate scales by $`a^{2^u+2^v}`$. Adding a binary affine map does not affect the condition.

## The scalar action and the mask sum

APN means that each nonzero derivative takes each value at most twice. Plateaued means that the nonzero Walsh coefficients of each component have a common absolute value. For a nonzero binary output mask $`v`$ let that value be $`\lambda_v`$ and put $`w_v=(\lambda_v^2/Q-1)/3`$. The weights are nonnegative by Parseval. [Mihaila and Thornburgh, Proposition 4.8 and Corollary 4.9](https://arxiv.org/pdf/2509.02280v3#page=12), on separating the zero mask, give

```math
 \sum_{v\ne0}w_v=T,\qquad
 \mu_t=\sum_{v\ne0,\ v(t)=0}w_v.
```

The average over nonzero offsets is $`T(Q/2-1)/(Q-1)`$. There is no nonzero affine component. Indeed it would use weight $`T`$ on its own. The remaining masks would be bent, contrary to [Lemma 4.12 of the same paper](https://arxiv.org/pdf/2509.02280v3#page=14) applied to a complementary hyperplane.

Consequently the values $`B(x,y)=F(x+y)+F(x)+F(y)+F(0)`$ span $`Y`$. Otherwise an annihilating nonzero mask would give an affine component. Since $`L_aB(x,y)=B(ax,ay)`$, the maps are unique and satisfy $`L_aL_b=L_{ab}`$. The graph automorphism $`(x,y)\mapsto(ax,L_a y+A_a(x))`$ preserves triple sums, so $`\mu_t=\mu_{L_a t}`$.

Fix $`v,t`$. Define $`p(a)=v(L_a t)`$ for $`a\ne0`$ and $`p(0)=0`$. Expressing $`t`$ as a sum of values of $`B`$ shows that $`p`$ has binary degree at most $`d`$, including at zero. The polynomial $`1+p`$ is nonzero at zero. Its weight is at least $`2^{k-d}`$ by the binary Reed–Muller minimum distance. Indeed, for any monomial of maximal degree, fixing the other coordinates leaves an odd number of ones. This gives the first fraction of zeros on $`K^\times`$.

For the second fraction, if $`p`$ is nonzero we will show that its bias over $`K`$ has absolute value at most $`\epsilon_t`$. Removing zero, at least $`(q-2-q\epsilon_t)/2`$ nonzero scalars give value zero. Both lower bounds also hold if $`p`$ vanishes identically. Averaging the mask sum over $`a`$ and using nonnegativity gives the theorem once we prove the bias bound.

## A sparse polynomial estimate

The sparse character estimate follows the approach of [Kaufman and Lovett](https://eccc.weizmann.ac.il/report/2010/065/) and [Ben-Sasson, Ron-Zewi and Sudan, Theorem 5.5](https://people.csail.mit.edu/madhu/papers/2012/sparse-affine-full.pdf#page=19). Here is a direct binary proof with the count of exponents in the reduced polynomial.

The unique polynomial of degree below $`q`$ representing $`p`$ has the form

```math
 p(a)=\sum_{S}c_S\prod_{i\in S}a^{2^i},\qquad
 \varnothing\ne S\subseteq\mathbb Z/k,\quad |S|\le d.
```

Indeed binary linear coordinate functions on $`K`$ are traces of scalar multiples of $`a`$. In their products combine equal indices by carrying, using $`a^{2^k}=a`$. This never increases weight. All resulting exponents are between 1 and $`q-2`$ because $`d\lt k`$. The support is cyclic since squaring the Boolean function fixes it and shifts all indices by one.

There are at most $`h_t`$ nonzero coefficients. To see this, take the $`K`$-span of all functions $`a\mapsto p(ba)`$ for $`b\ne0`$. They are obtained by applying the linear forms $`vL_b`$ to $`L_at`$ (extended by zero). Their span therefore has dimension at most $`h_t`$ even over $`K`$. In the monomial basis the coefficient columns are the distinct multiplicative characters $`b\mapsto b^{\sum_{i\in S}2^i}`$ times $`c_S`$. The characters are linearly independent by the polynomial root bound, proving the claim.

Let $`e`$ be the largest support size of a monomial with nonzero coefficient. If $`e=1`$ the bias vanishes. Otherwise view the top supports as edges on $`k`$ cyclic indices. Every vertex lies in at most $`eh_t/k`$ edges by cyclic symmetry, and shares an edge with at most $`e(e-1)h_t/k`$ other vertices.

We use a rank bound. If $`R(z)=\sum_{j\in J}b_jz^{2^j}`$ is a nonzero binary linear map on $`K`$ with $`s`$ nonzero coefficients, its binary rank is at least $`k/s`$. The $`k`$ polynomials representing the successive Frobenius powers of its output have coefficient rows of support size $`s`$. Together they meet every column, so a row basis needs at least $`k/s`$ rows. If the image has binary dimension $`r`$, all powers are $`K`$-linear combinations of its $`r`$ binary coordinate functions. Uniqueness of the reduced representative proves the rank bound.

Take successive differences $`D_z g(a)=g(a+z)+g(a)`$ in independent uniform directions. As long as each difference has decreased top size by exactly one, the current top monomials are subsets of original top edges, by direct expansion. At top size $`j\ge2`$, choose a $`(j-1)`$-set $`A`$ inside a current top edge. Its coefficient after the next difference is

```math
 \sum_{\ell\notin A} c'_{A\cup\{\ell\}} z^{2^\ell},
```

where the primes denote current coefficients. This polynomial is nonzero, and every contributing index shares an original edge with any fixed vertex of $`A`$. The rank bound shows that the chance of dropping by more than one is at most $`2^{-\lceil k^2/(d(d-1)h_t)\rceil}`$.

Write $`b(g)=\mathbb E_a(-1)^{g(a)}`$. Iterating $`b(g)^2=\mathbb E_z b(D_zg)`$ and Cauchy–Schwarz gives

```math
 |b(p)|^{2^{e-1}}\le
 \mathbb E_{z_1,\ldots,z_{e-1}} b(D_{z_{e-1}}\cdots D_{z_1}p).
```

Unless a drop was larger than one, the last polynomial is nonconstant affine and has zero bias. A union bound over $`e-1`$ steps, with $`e\le d`$ and the trivial bound one, gives $`\epsilon_t`$ as asserted.

## A different criterion using subspaces

For quadratic $`F`$, $`B`$ is alternating bilinear. Every binary plane (two-dimensional subspace) on which $`B`$ takes value $`t`$ at a basis gives one triple for $`(0,F(0)+t)`$, consisting of its three nonzero inputs. Conversely all such triples have that form. For any nonzero $`x`$, the kernel of $`B(x,\cdot)`$ is the span of $`x`$, by APN.

Let $`U_i`$ be input subspaces of dimensions $`d_i\ge3`$ with pairwise intersection dimension at most one. Suppose for each $`i`$ an output space of dimension $`d_i`$ contains both $`t`$ and $`B(U_i,U_i)`$. Then

```math
 \mu_t\ge\sum_i
 \begin{cases}
 (2^{d_i}-2)/6 & d_i\ \text{odd},
 \\ 2^{d_i/2-1}-1 & d_i\ \text{even}.
 \end{cases}
```

Indeed the restriction followed by passage to the quotient by the specified output space is affine by polarization. Subtract a lift of this affine map on the restriction. The new map to the specified space remains quadratic APN. The planes it counts are disjoint from those counted by every other restriction. For even dimension use [Mihaila and Thornburgh, Theorem 4.13](https://arxiv.org/pdf/2509.02280v3#page=14). In odd dimension each nonzero alternating mask has a nonzero radical. Each nonzero input belongs to the radical of exactly one nonzero mask by the kernel statement. There are equally many nonzero inputs and nonzero masks, so the image hyperplanes of the polar maps run through all hyperplanes once. Exactly $`2^{d_i-1}-1`$ contain $`t`$, and each plane accounts for three such inputs.

In particular let $`V=K^2`$ and $`F(x,y)=(xy,G(x,y))`$ up to adding a binary affine map, where $`k\ge3`$. For $`t=(0,b)`$, $`b\ne0`$, the first polar coordinate is a determinant, so every counted plane belongs to exactly one field line. Applying the preceding argument on the $`q+1`$ lines gives

```math
 \mu_t=\frac{(q+1)(q-2)}6\quad(k\ \text{odd}),\qquad
 \mu_t\ge(q+1)(2^{k/2-1}-1)\quad(k\ \text{even}).
```

This last argument requires no symmetry of $`G`$.

## Scope and checks

The unrestricted minimum remains open. The sharper [three-to-one result of Mihaila and Thornburgh, Theorem 4.19](https://arxiv.org/pdf/2509.02280v3#page=17) is prior work. The separate [concentration argument](https://github.com/1337isnot1337/solved-conjectures/blob/ec13a309bb43def5b3a0a55fa45705c188a19a8c/research/plateaued-apn-exclude-multiplicities/concentration.md) controls almost all offsets of general quadratic maps. Scalar averaging can also work when $`q`$ is far smaller than $`\sqrt Q`$, for instance if $`n=4k`$, and applies to plateaued maps of higher bounded degree. No assertion of a new family of APN maps or of a first general sparse character-sum theorem is intended.

[Exact checks](check_scalars.py) used Python 3.12.3 on homelab with assertions enabled. They checked the bias and weight estimates for all 63 and 16,383 nonzero Boolean functions vanishing at zero of degree below $`k`$ in dimensions 3 and 4 respectively, using the rank of their multiplicative translates. For $`k=3,4,5,6`$ they also enumerated planes for

```math
 G(x,y)=x^3+(k\bmod 2)xy^2+cy^3
```

with the first field element $`c`$ in the specified polynomial basis for which $`G(x,1)`$ has no root. Nonzero polar values on all planes verified APN. The minimum multiplicities were 9, 37, 165 and 661. The script verified the scalar orbits, the two inequalities and the exact decomposition by field lines. These checks support the written proof.

Cinna Davis directed this research. Codex developed the argument and checked it on 12 December 2026. No independent mathematical review or Lean verification was performed. The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1753) contains the bounded source audit, with [the scalar argument](https://github.com/1337isnot1337/solved-conjectures/issues/1753#issuecomment-7650337241) and [the subspace argument](https://github.com/1337isnot1337/solved-conjectures/issues/1753#issuecomment-7650007261).
