# A sixth-power upper bound for four-term progressions in Fourier-uniform sets

## Result

Write $`G_N=\mathbb Z/N\mathbb Z`$ with normalized counting measure. For an increasing tuple $`a=(a_1,\ldots,a_k)`$ of integers, count ordered progressions, including zero step, by

```math
\Lambda_a(A)=\mathbb E_{n,d\in G_N}\prod_{i=1}^k 1_A(n+a_i d).
```

**Theorem.** Fix an even $`k\ge4`$ and any nonempty finite collection $`\mathcal A`$ of such tuples of length $k$. For every fixed $`0\lt\alpha\lt 1`$ there are sets $`A_N\subseteq G_N`$ with

```math
\left\|1_{A_N}-\alpha\right\|_{U^{k-2}}=o(1),
\qquad
\limsup_{N\to\infty}\max_{a\in\mathcal A}\Lambda_a(A_N)
\le C_{\mathcal A}\alpha^{2k-2}.
```

The density tends to $`\alpha`$. The constant is independent of $`\alpha`$, and $N$ runs through all positive integers. For $`a=(0,1,2,3)`$ this gives $`\rho_4(\alpha)\ll\alpha^6`$ in [Deng, Tidor and Zhao's notation](https://arxiv.org/abs/2307.06914), since $`U^2`$-uniformity is Fourier uniformity.

The exponent is fixed. The question whether every power is possible remains open. The improvement concerns even, symmetric patterns. Deng, Tidor and Zhao already give superpolynomial decay for each odd or nonsymmetric pattern.

## Idea

In the [Deng–Tidor–Zhao torus construction](https://doi.org/10.1017/S0305004125000106), put an interval of length $`\alpha`$ over each horizontal coordinate $x$. For a four-term progression the four vertical coordinates satisfy $`y_1-3y_2+3y_3-y_4=0`$ on the circle. We choose interval heights so this equation forces the horizontal step into a set of measure $`O(\alpha^3)`$. The three free vertical coordinates then contribute another factor $`\alpha^3`$.

The key is to use a finite-field norm **as the height itself**, up to a bounded correction that controls carries. The third difference of a cubic norm along a line is six times the norm of the step. In this way the vertical equation tests a step directly. We avoid the quadratic size cost of encoding an arbitrary four-term coloring by labels with no nontrivial binomial relations. The field norm construction builds on [Shi and Dong](https://arxiv.org/abs/2607.20752v2).

## 1. Weights and a separation property

Put $`r=k-1`$ and $`s=k-2`$. For each tuple set

```math
c_i=\prod_{\ell\ne i}(a_i-a_\ell),\qquad
D=\mathop{\mathrm{lcm}}_i |c_i|,\qquad
\lambda_i=D/c_i.
```

These are integers with signs. Lagrange interpolation, by comparing the coefficient of $`T^r`$, gives

```math
\sum_i\lambda_i f(a_i)=D[T^r]f(T)\qquad (\deg f\le r).
\tag{1}
```

This applies over the rationals, and over any field where the nodes remain distinct and $D$ is invertible.

We will need $`\sum_{i=1}^t\lambda_i\ne0`$ for each $`1\le t\lt k`$. Dividing by $D$, this sum is the leading coefficient of the polynomial of degree at most $`t-1`$ interpolating

```math
g(z)=\prod_{j=t+1}^k(z-a_j)^{-1}
```

at the first $t$ nodes. For $`t=1`$ this is nonzero. Otherwise repeated Rolle applied to $g$ minus its interpolant identifies the coefficient with $`g^{(t-1)}(\xi)/(t-1)!`$ for some $`a_1\lt\xi\lt a_t`$. All derivatives of $`(-1)^{k-t}g`$ are strictly positive on this interval by the product rule. This proves the separation property.

## 2. Keeping the digits affine

Write $`\mathbb T=\mathbb R/\mathbb Z`$, use representatives in $`[0,1)`$, and write $`\{z\}`$ for fractional part and $`\|z\|_{\mathbb T}`$ for distance to the nearest integer. Fix the following constants for the entire family.

- Let $H$ be the largest span $`a_k-a_1`$ and let $L$ be the least common multiple of the positive differences within all the tuples.
- Put $`B=4H`$ and $`M=LB`$. For an integer $`p\gt H`$ attach to $x$ the indices $`b_j(x)=\lfloor M\{p^j x\}\rfloor`$, for $`1\le j\le r`$.

**Lemma.** Let $`x_i=x+a_i d`$ in $`\mathbb T`$. Suppose that at each scale, every bin has total weight zero, meaning

```math
\sum_{i:\ b_j(x_i)=b}\lambda_i=0
\qquad(1\le j\le r,\ 0\le b\lt M).
\tag{2}
```

Then $`\{p^j Lx_i\}`$ is affine in $`a_i`$ over the reals, separately for every $j$.

**Proof.** Fix $j$. Since no weight is zero, two indices in the same bin exist. If their nodes differ by $q$, then $`\|p^j qd\|_{\mathbb T}\lt 1/M`$. As $`q\mid L`$,

```math
\|p^j Ld\|_{\mathbb T}\lt L/(qM)\le1/B.
```

Before taking fractional parts, we can therefore lift the scaled points to a monotone affine sequence with total span less than $`H/B=1/4`$, using the shortest signed step. If taking fractional parts crosses an integer, a nonempty proper prefix lies in one half of the circle and the complementary suffix in the other. This includes an endpoint exactly at the cut whenever the integer parts differ.

The half containing $`\{p^j Lx_i\}`$ is determined by $`b_j(x_i)`$ because $`M=LB`$ and $B$ is even. Thus this prefix is a union of bins, contradicting (2) and the separation property. There is no change in integer part. This proves the lemma.

Take a prime $`p\gt H`$. Define the digit vector

```math
v(x)=\left(\lfloor p^j Lx\rfloor\bmod p\right)_{j=1}^r
\in\mathbb F_p^r.
```

These are precisely the first $r$ base-$`p`$ digits of $`\{Lx\}`$ with the floor convention at boundaries. Under (2) there exist $`u,h\in\mathbb F_p^r`$ such that

```math
v(x_i)=u+a_i h.
\tag{3}
```

Indeed, for real lifts of $x,d$, subtract the affine fractional parts in the lemma from $`p^j L(x+a_i d)`$. The resulting integers are affine in $`a_i`$. Their slope is a rational with denominator dividing $`a_2-a_1`$, hence can be reduced modulo $p$, as can the intercept. Changing a lift of $`x_i`$ changes the floor by a multiple of $p$.

## 3. Encoding the norm and the bins

Choose a basis of $`\mathbb F_{p^r}`$ over $`\mathbb F_p`$. Let $P$ be the determinant of multiplication by the field element with the given coordinate vector. It is a homogeneous polynomial of degree $r$ with $`P(h)=0`$ exactly when $`h=0`$. Use its representative in $`\{0,\ldots,p-1\}`$ in integer expressions.

Set $`W=\max_{a\in\mathcal A}\sum_i|\lambda_i|`$, $`R=W+1`$, $`Q=R^{rM}`$, and $`m=pQ`$. The following single label lies in $`[0,m)`$.

```math
C(x)=\sum_{j=1}^r R^{(j-1)M+b_j(x)}+Q P(v(x)).
\tag{4}
```

**Key implication.** For each tuple in the family,

```math
\sum_i\lambda_i C(x_i)\equiv0\pmod m
\quad\Longrightarrow\quad
\|(a_2-a_1)Ld\|_{\mathbb T}\lt p^{-r}.
\tag{5}
```

First reduce modulo $Q$. Each signed base-$`R`$ coefficient has absolute value at most $`W\lt R`$. Reducing modulo $R$ and dividing successively forces every coefficient to vanish. This is (2). The entire contribution of these coefficients is now zero over the integers. Dividing by $Q$ and using (3) and (1) gives in $`\mathbb F_p`$

```math
0=\sum_i\lambda_i P(u+a_i h)=D P(h).
```

Here the coefficient of degree $r$ is $`P(h)`$ by homogeneity, and $`p\nmid D`$ since all node differences are smaller than $p$. So $`h=0`$. The first $r$ digits of all $`\{Lx_i\}`$ agree, which proves (5).

## 4. Intervals and the progression count

For sufficiently small fixed $`\alpha`$, choose $p$ by Bertrand's postulate so that

```math
\frac{1}{4WQ\alpha}\le p\le\frac{1}{2WQ\alpha},
\qquad p\gt H.
```

For example apply it to the floor of the left endpoint. Put

```math
I_x=[C(x)/m,\ C(x)/m+\alpha)\subset[0,1),\qquad
A_N=\{n\in G_N:\ n^s/N\bmod 1\in I_{n/N}\}.
```

Each slice has length $`\alpha`$ and the defining region in $`\mathbb T^2`$ is a finite union of half-open rectangles for fixed $`\alpha`$.

For $`n,d\in G_N`$ set $`x=n/N,\ t=d/N`$, and $`y_i=(n+a_i d)^s/N`$ modulo one. By (1), $`\sum_i\lambda_i y_i=0`$ on the circle. If all $k$ terms belong to $`A_N`$, each $`y_i`$ differs from its interval's left endpoint by less than $`\alpha`$. The weighted error is smaller than $`W\alpha\le1/(2m)`$. The weighted left endpoints lie on the $`1/m`$ grid, so their sum must vanish modulo one. Applying (5), membership forces the two conditions

```math
\|(a_2-a_1)Lt\|_{\mathbb T}\lt p^{-r},
\qquad y_i\in I_{x+a_i t}\quad(1\le i\le r).
\tag{6}
```

Under uniform $`n,d`$ the vector $`(x,t,y_1,\ldots,y_r)`$ becomes Haar equidistributed on $`\mathbb T^{r+2}`$, as verified below. The boundary of (6) has measure zero. Multiplication by the nonzero integer $`(a_2-a_1)L`$ preserves Haar probability. Thus

```math
\limsup_{N\to\infty}\Lambda_a(A_N)
\le 2p^{-r}\alpha^r
\le 2(4WQ)^r\alpha^{2r}.
```

The construction is simultaneous because the fixed constants and $C$ are common to the family. The maximum over finitely many tuples preserves the bound. For the remaining densities, keep the same interval length with every left endpoint zero and enlarge the constant using the trivial bound one.

## 5. Equidistribution and uniformity

Here are details of the transfer to cyclic groups. They also explain the order of limits. The construction is fixed before $N$ tends to infinity.

For any fixed nonconstant integer polynomial $P_0$ in finitely many variables, the average of $`\exp(2\pi i P_0(z)/N)`$ on the product of cyclic groups tends to zero. For a linear polynomial this follows from orthogonality for all large $N$. Otherwise choose a coordinate appearing in the top homogeneous part. Average the phase over shifts by $`1,\ldots,J`$ in that coordinate. Translation invariance preserves the mean. Cauchy–Schwarz bounds the squared mean by the mean square of this shifted average. Its diagonal contributes $`1/J`$. Each off-diagonal term tends to zero by induction since the difference polynomial has degree exactly one less. Let $J$ tend to infinity.

For (6), any nontrivial character gives such a polynomial. In degree $s$, the $`r=s+1`$ forms $`(n+a_i d)^s`$ for $`i\le r`$ are linearly independent over the rationals by the Vandermonde determinant. The two linear coordinates are independent and $`s\ge2`$. The character criterion proves the stated equidistribution.

For the $`U^s`$ norm take a uniform cube $`z_\omega=n+\omega\cdot h`$, $`\omega\in\{0,1\}^s`$. The vector consisting of $`n/N,h/N`$ and all $`z_\omega^s/N`$ modulo one becomes Haar equidistributed. Indeed, the degree-$`s`$ forms are linearly independent. For each $`S\subseteq\{1,\ldots,s\}`$, the coefficient of $`n^{s-|S|}\prod_{j\in S}h_j`$ in $`\sum_\omega b_\omega z_\omega^s`$ is a nonzero scalar times $`\sum_{\omega:\ \omega_j=1\ (j\in S)} b_\omega`$. Starting with the largest sets and descending forces every $`b_\omega=0`$ if the polynomial vanishes.

In the limiting cube average for $`1_{A_N}-\alpha`$, condition on the horizontal coordinates. The vertical coordinates are independent uniform points, and every centered factor has mean zero. These functions are real and the boundaries of their discontinuity sets are null. Thus the $`2^s`$-th power of the norm tends to zero. The same argument at one vertex gives the density. This completes the proof.

## What this gives in the original formulation

[Ruzsa’s Problem 3.2 in Croot and Lev](https://ecroot.math.gatech.edu/E2S-01-11.pdf) asks for density **at least** $c$, a vanishing normalized fourth moment of the nonzero Fourier coefficients, and at most $`c^b N^2`$ four-term progressions. Here $b$ denotes the requested exponent. The theorem gives these three conditions for every fixed $`b\lt6`$, including the integer $`b=5`$.

Indeed, take $`\alpha=c`$ and adjust the cardinality to $`\lceil cN\rceil`$ by changing $`o(N)`$ elements. Each altered element affects at most $`4N`$ ordered progressions. The four vertices of a random two-dimensional cube are individually uniform, so the probability of hitting an altered element is also ## What this gives in the original formulation

[Ruzsa’s Problem 3.2 in Croot and Lev](https://ecroot.math.gatech.edu/E2S-01-11.pdf) asks for density **at least** $c$, a vanishing normalized fourth moment of the nonzero Fourier coefficients, and at most $`c^b N^2`$ four-term progressions. Here $b$ denotes the requested exponent. The theorem gives these three conditions for every fixed $`b\lt6`$, including the integer $`b=5`$.

Indeed, take $`\alpha=c`$ and adjust the cardinality to $`\lceil cN\rceil`$ by changing $`o(N)`$ elements. Each altered element affects at most $`4N`$ ordered progressions. o(1)`$. Thus for $k=4$ the adjustment changes the centered $`U^2`$ fourth power by $`o(1)`$. By the Fourier identity for $`U^2`$, this controls the required nonzero fourth moment. For $c$ sufficiently small, $`C c^6\lt c^b`$. Discard a finite initial segment to obtain the inequality for every member of the sequence.

The multiplicative constant prevents deducing the coefficient-one assertion for $`b=6`$ from this estimate. It also leaves open [Ben Green’s Problem 13](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf), which asks about a lower bound with exponent 100.
