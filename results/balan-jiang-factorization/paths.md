# A lower bound within a power of the logarithm

**Written partial result, 12 December 2026.** For the positive factorization constant in [Bandeira's Open Problem 11](https://ems.press/content/serial-article-files/49476#page=12), there is an absolute $`c>0`$ such that, for all sufficiently large $`n`$,

```math
 C_n\ge c\,\frac{n}{(\log n)^3\log\log n} .
```

The examples are real positive definite and the estimate holds for complex decompositions. This replaces the loss $`n^\varepsilon`$ for fixed $`\varepsilon>0`$ in the [earlier lower bound](lower.md) by a polylogarithmic loss. The [upper bound](README.md) has exponent 2 on the logarithm. The order up to constants is still open. [Issue #1513](https://github.com/1337isnot1337/solved-conjectures/issues/1513) · [Mixing lemma](mixing.md) · [Audit](paths-audit.md)

## Idea

Take a path of Euclidean spaces with orthogonal changes of coordinates along its edges. In a common basis the quadratic form is just the energy of the path, with weak penalties at the endpoints. The two endpoint subspaces are separated, so we can subtract a small multiple of the identity. In the original bases all transitions are sparse.

To test a factor, take a weighted sum from each side. The weights change gradually in a common middle interval. For a cheap factor the interaction of the sums across the middle can be large only on a small set of middle coordinates. On either side, those large coordinates survive summation at the endpoint, even after the other coordinates are included. This makes a certain quadratic form almost nonnegative on cheap factors. Its trace pairing with our matrix is strictly negative.

## Parameters and changes of basis

Write $`N=2^p`$. For the [mixing lemma](mixing.md) with tolerance $`1/4`$, let $`c_*`$ be the exponential rate in (1) of that lemma. Choose a fixed positive integer $`b`$ so large that $`b c_*/4>2\log 33+1`$. Use $`b`$ parallel copies of $`\mathbb R^N`$ at each time. Fix a sufficiently small constant $`\eta>0`$ depending on $`b`$, specified below. Take $`m=\lceil C_1p\rceil`$ with a fixed constant large enough for the lemma at both tolerances $`1/4`$ and $`\eta/10`$. Increasing the depth constant leaves the rate $`c_*`$ available. Set

```math
 T=3m+1,\quad n_p=(T+1)bN,\quad
 s=\lfloor\alpha N\rfloor,\quad k=\lfloor\beta N/\log p\rfloor .
```

Here $`\alpha,\beta>0`$ are small constants chosen in that order after $`\eta`$ is fixed. For each copy $`i=1,\ldots,b`$ take independent products $`L_i,R_i`$ from the lemma, each with $`m`$ steps, and a diagonal $`D_i`$ with independent uniform signs. All choices are mutually independent, also across copies.

For a vector $`x`$ write $`x_{it}\in\mathbb R^N`$ for its coordinates in copy $`i`$ at time $`0\le t\le T`$. Define transported vectors $`y_{it}=O_{it}x_{it}`$ as follows.

1. At time zero $`O_{i0}=L_i`$. For each successive time through $`m`$ discard the rightmost remaining step of $`L_i`$, reaching the identity.
2. At times $`m+1`$ through $`2m`$ the matrix is the identity.
3. At time $`T`$ take $`O_{iT}=D_i R_i`$. For successive times running backwards to $`2m+1`$ discard the rightmost remaining step of $`R_i`$, reaching $`D_i`$.

Thus $`O_{it}^T O_{i,t+1}`$ has at most two nonzeros per row. Write $`y_t=(y_{it})_{i=1}^b`$. Define two isometries from $`\mathbb R^N`$ to $`\mathbb R^{bN}`$ by

```math
 Ju=b^{-1/2}(L_i u)_i,\qquad Ku=b^{-1/2}(D_i R_i u)_i .
```

We first check that

```math
 \|J^T K\|\le 1/2
 \tag{1}
```

holds with probability tending to one. Norms without subscripts on matrices are Euclidean operator norms. Condition on all $`D_i,R_i`$. The good events of the mixing lemma for the $`L_i`$ at tolerance $`1/4`$ hold simultaneously with probability tending to one. For fixed unit $`u,v`$ the event that copy $`i`$ is good and $`|\langle L_i u,D_i R_i v\rangle|>1/4`$ has probability at most $`\exp(-c_*N)`$, independently across copies.

Take a $`1/16`$-net of the unit sphere of cardinality at most $`33^N`$ by the volume bound. If (1) fails there is a net pair with absolute pairing greater than $`7/16`$, since approximating a maximizing pair loses at most $`2\|J^T K\|/16`$. The pairing is the average over the copies, with each term bounded by one in modulus. More than $`b/4`$ terms must exceed $`1/4`$ in modulus. Thus the probability that all copies are good but (1) fails is at most

```math
 33^{2N}2^b\exp(-c_*Nb/4)=o(1).
```

## A positive definite matrix of small entrywise norm

Let $`P=JJ^T`$, $`Q=KK^T`$, $`\lambda=1/(100T^2)`$. Define $`A`$ in the original coordinates by

```math
 x^T A x =
 \sum_{t=0}^{T-1}\|y_{t+1}-y_t\|_2^2+
 \frac{\|(I-P)y_0\|_2^2+\|(I-Q)y_T\|_2^2}{T}
 -\lambda\sum_{t=0}^T\|y_t\|_2^2 .
 \tag{2}
```

Assume (1). Then $`\|P+Q\|\le3/2`$ by taking the Gram matrix of the concatenation of $`J,K`$. Write $`E`$ for the first sum in (2) and $`d_0,d_T`$ for the two endpoint distances. We have

```math
 \tfrac12\|y_0\|_2^2\le d_0^2+\|(I-Q)y_0\|_2^2
 \le d_0^2+2d_T^2+2TE .
```

Now $`\|y_t\|_2^2\le 2\|y_0\|_2^2+2TE`$. Summation gives a bound of $`20T^2(E+(d_0^2+d_T^2)/T)`$ on the last sum of norms in (2), proving positive definiteness. In the original coordinates both endpoint projections simply average the $`b`$ copies. In each copy all transitions have row sum in absolute values at most $`\sqrt2`$. Thus

```math
 \sum_{j,l}|A_{jl}|=O(bNT).
 \tag{3}
```

## The test on one vector

Let $`f_t`$ equal one through time $`m+1`$, decrease linearly to zero at time $`2m+1`$, and remain zero. Put $`g_t=1-f_t`$. For each copy define

```math
 a_i=\sum_t f_t y_{it},\qquad
 z_i=D_i\sum_t g_t y_{it},\qquad q_i=\sum_t\|x_{it}\|_1 .
```

The test is the quadratic form

```math
 F(x)=\left\|\sum_i L_i^T a_i\right\|_2^2
      +\left\|\sum_i R_i^T z_i\right\|_2^2
      +2\sum_i\langle a_i,D_i z_i\rangle .
 \tag{4}
```

Write $`H(x)=\sum_i(\|a_i\|_2^2+\|z_i\|_2^2)`$. With probability tending to one we have **for every real vector** $`x`$,

```math
 F(x)\ge -(3b+1)\eta\left(2H(x)+4\|x\|_1^2/k\right).
 \tag{5}
```

Here are the details. The vectors $`a_i`$ are combinations, of total absolute coefficient sum at most $`q_i`$, of columns of the left changes of basis and the identity. The corresponding right dictionary for $`z_i`$ consists of columns of the products obtained by dropping initial steps of $`R_i`$ and the identity. On the middle interval a sign can be absorbed into a coefficient. Thus neither dictionary depends on any $`D_i`$. Each has at most $`(T+1)N`$ unit vectors.

For either dictionary call the intersection of the Euclidean unit ball with $`\sqrt{k}`$ times the convex hull of the signed columns and zero its test set. Put $`r_i=\|a_i\|_2+q_i/\sqrt{k}`$, $`w_i=\|z_i\|_2+q_i/\sqrt{k}`$. Then $`a_i/r_i`$ and $`z_i/w_i`$ belong to their test sets, taking a zero quotient as zero.

At any fixed positive accuracy $`\epsilon`$ these sets have internal Euclidean nets with logarithmic cardinality $`O_\epsilon(k\log p)=O_\epsilon(\beta N)`$. Indeed approximate a point by an average of $`l=\lceil4k/\epsilon^2\rceil`$ independent samples from the scaled signed dictionary and zero, with the prescribed mean. The expected squared error is at most $`k/l`$. There are at most $`\binom{2(T+1)N+l}{l}`$ possible multisets. For each ball of radius $`\epsilon/2`$ meeting the test set take one point in that intersection. The unit ball on at most $`s`$ coordinates has a net with logarithmic cardinality $`O_\epsilon(s\log(eN/s))`$ by the usual volume bound on each support. Choose $`\epsilon=\eta/20`$ and then $`\alpha`$ small enough that the sparse net has log size below $`cN/4`$ for the mixing lemma. For each fixed $`\beta>0`$, the multiset bound uses $`\log(e(2(T+1)N+l)/l)=O(\log p)`$ with an absolute implied constant for all sufficiently large $`p`$. Choose $`\beta`$ small enough that each dictionary net has log size below both $`cN/4`$ and $`s\eta^2/100`$.

For $`i\ne j`$, with probability tending to one,

```math
 |\langle L_i^T u,L_j^T v\rangle|\le\eta
 \tag{6}
```

for every $`s`$-sparse unit-ball vector $`u`$ and every $`v`$ either in the left test set of copy $`j`$ or in the $`s`$-sparse unit ball. Indeed condition on all of copy $`j`$. Apply the mixing lemma to $`L_i`$ with inputs $`L_j^T v`$ and tests $`u`$ on the nets, then use norm preservation and take $`\epsilon\le\eta/20`$. The same argument gives (6) with $`R`$ and the right test sets. There are only constantly many pairs. In particular there is no need to net the entire random dictionary of copy $`i`$ independently of its own product.

For the central signs, with probability tending to one, simultaneously over the left and right test sets in each copy,

```math
 |\langle u,D_i v\rangle|\le h_s(u) h_s(v)+\eta .
 \tag{7}
```

Condition on the dictionaries. For a net pair take the intersection of their top $`s`$ coordinate sets. There Cauchy–Schwarz gives the first term. Off the intersection the sum of $`u_j^2 v_j^2`$ is at most $`2/s`$, since at least one of the squared coordinates is at most $`1/s`$. The sign sum there exceeds $`\eta/2`$ in absolute value with probability at most $`2\exp(-s\eta^2/16)`$. The logarithm of the pair count is at most $`s\eta^2/50`$. Pass to the full sets using that $`h_s`$ is 1-Lipschitz.

Let $`a_i^0`$ retain only the top $`s`$ entries of $`a_i`$. Use $`\|v\|_2^2\ge2\langle u,v\rangle-\|u\|_2^2`$ with $`v=\sum L_i^T a_i`$ and $`u=\sum L_i^T a_i^0`$. The diagonal terms give $`\sum h_s(a_i)^2`$. All off-diagonal terms together cost at most $`3b\eta\sum r_i^2`$ by (6) and Cauchy–Schwarz. Apply the same argument on the right. By (7), the cross term of (4) loses at most $`2\sum h_s(a_i)h_s(z_i)+2\eta\sum r_iw_i`$. Completing squares gives (5) since $`\sum(r_i^2+w_i^2)\le 2H(x)+4\|x\|_1^2/k`$.

## Pairing with the path

Fix choices satisfying (1) and (5), possible by the two probability bounds. Let $`A=\sum_x xx^T`$ be any finite real decomposition, summing with multiplicities. For a quadratic form with matrix $`M`$ its sum on the factors is $`\mathop{\mathrm{tr}}(MA)`$. We compute in the transported coordinates, an orthogonal change of basis.

For the first square of (4) the spatial map is $`\sqrt b J^T`$, and for the second it is $`\sqrt b K^T`$. Each has squared Frobenius norm $`bN`$, as does the identity in the cross term, which pairs the two weighted sums in the common basis. The boundary penalties in (2) contribute zero. Indeed the nonzero weight at each end uses the matching projection, and the product of the two weights is zero there. Thus with $`\Delta f_t=f_{t+1}-f_t`$ and likewise for $`g`$,

```math
 \sum_x F(x)=bN\left(\sum_{t=0}^{T-1}(\Delta f_t+\Delta g_t)^2
 -\lambda\sum_{t=0}^T(f_t+g_t)^2\right)
 =-bN\lambda(T+1).
```

For $`H`$ the two spatial maps are orthogonal, so the boundary penalties contribute at most $`2bN/T`$. The two gradient energies each equal $`1/m`$. Dropping the negative shift gives

```math
 \sum_x H(x)\le bN(2/m+2/T)\le10bN/T .
```

Choose $`\eta`$ so that $`20(3b+1)\eta\le1/200`$. Summing (5) proves $`\sum_x\|x\|_1^2\ge c'kbN/T`$ for an absolute $`c'>0`$. A complex decomposition of this real matrix gives a real one by splitting real and imaginary parts. The cost cannot increase, by the triangle inequality in two dimensions applied to the pairs of absolute values. The lower bound therefore holds also for complex factors.

Dividing by (3) yields $`C_{n_p}\ge c''k/T^2`$. This is at least a constant times $`N/(p^2\log p)`$, and $`n_p`$ is of order $`Np`$. Finally $`n_{p+1}/n_p`$ stays bounded. Padding with zero rows and columns preserves both costs, since a zero diagonal forces every factor to vanish there. If positive definiteness is desired at intermediate orders, append a positive diagonal block of entrywise norm at most that of the example. Restricting factors back to the first block retains the lower bound up to a factor two. This proves the assertion.

## An upper bound specific to these examples

For the random products the [moving-cut estimate](path-order.md) now matches the lower bound with probability tending to one. Here is a limitation that holds even without the random spreading hypothesis. For **any** choices of the changes of basis above satisfying (1), the matrix (2) satisfies

```math
 \frac{\gamma_+(A)}{\sum_{j,l}|A_{jl}|}
 \le C \frac{n_p}{(\log n_p)^3}.
 \tag{8}
```

In particular a better test on these same examples can save at most a factor of order $`\log\log n_p`$. This is not a bound on all positive semidefinite matrices.

To prove (8), keep the two ends and a bounded number of intermediate times, partitioning the path into intervals with lengths between $`p/8`$ and $`p/2`$. For instance use $`\lceil 3T/p\rceil`$ intervals as equal in length as possible. Here $`T`$ is a fixed multiple of $`p`$ up to rounding, and $`p`$ is large. Write $`C`$ for the retained coordinates and $`I`$ for their complement in this argument. Eliminate $`I`$. The two positive semidefinite summands in the resulting decomposition of $`A`$ are

```math
 A_{:,I} A_{I,I}^{-1} A_{I,:}
 \quad\text{and}\quad
 S=A_{C,C}-A_{C,I} A_{I,I}^{-1} A_{I,C}
```

with $`S`$ extended by zeros. The inverse exists by positive definiteness.

For the first summand work one interval $`[a,d]`$ and one copy at a time. Rotate every slice of this interval to the coordinates at $`a`$ by $`O_{ia}^T O_{it}`$. In these coordinates the interior block is a scalar tridiagonal matrix tensored with the identity, and the two couplings from the interior to the ends are negative identities. Thus the first summand from this interval and copy splits over the $`N`$ spatial coordinates, each supported on this interval. Factor the scalar positive semidefinite matrices separately. Returning to the original coordinates, each factor is supported on at most $`(d-a+1)2^{d-a}`$ positions, since each inverse transition has at most two nonzeros per column. Intervals may use different rotations at their common end since the summands are factored separately.

By Cauchy–Schwarz the cost of these factors is at most $`O(p 2^{p/2})`$ times their total squared Euclidean norm, bounded by $`\mathop{\mathrm{tr}} A=O(bNT)`$. Hence this part costs $`o(N^2/T)`$.

For the second summand the quadratic form of $`S`$ on arbitrary retained data is the minimum of (2) over the interior coordinates, by completing the square. Interpolate the retained vectors linearly in the transported coordinates. On $`[a,d]`$ the energy is $`\|y_a-y_d\|_2^2/(d-a)`$, and the two outer penalties have weight $`1/T`$. Discard the negative shift. Thus $`\|S\|=O(1/T)`$. There are $`O(bN)`$ retained coordinates. Cauchy–Schwarz now bounds the cost of any spectral decomposition of $`S`$ by $`O(bN)\mathop{\mathrm{tr}} S=O(N^2/T)`$, since $`b`$ is fixed.

Finally the diagonal of (2) alone contributes at least $`bNT`$ to the entrywise norm. Division gives (8). The same estimate holds for complex decompositions since the factors just constructed are real.
