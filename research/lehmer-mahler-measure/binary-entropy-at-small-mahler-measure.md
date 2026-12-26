# Binary entropy near Mahler measure one

Write $`s=m(F)=\log M(F)`$ for a monic integer polynomial with constant coefficient $`\pm1`$. Let $`h_2(F)`$ be the limiting Shannon entropy per digit of independent uniform binary words reduced modulo $`F`$, in nats. For every degree and all root multiplicities, if $`0<s\le1/100`$ then
```math
 (1-6s^{2/3})s\le h_2(F)\le s .
```
In particular the ratio tends uniformly to one as the logarithmic Mahler measure tends to zero. We use the full stationary binary sum in the smoothing argument of Breuillard and Varjú, estimating the Fisher information in the single direction where the Gaussian covariance changes. [Breuillard and Varjú, Proposition 13](https://arxiv.org/pdf/1510.04043#page=14).

A Gaussian mixture estimate now gives the stronger lower bound $`s-\tfrac23s^2+O(s^3)`$ even for the negative logarithm of the largest word probability per digit. It also extends the signed-factor reduction to the proposed sharp Lehmer bound. [Finite binary word fibers](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber).

## Stable companion and entropy

Concatenation gives subadditive discrete word entropies, hence a limiting rate. For each irreducible factor $`P`$ of multiplicity $`k`$, evaluate $`W^{(j)}(\alpha)`$ at one root $`\alpha`$ for $`0\le j<k`$. These values determine the residue by divisibility in characteristic zero. Each lies in the fixed lattice $`\mathbb Z[\alpha]`$, with conjugate coordinates bounded by $`C_F(N+1)^k\max(1,|\alpha_i|^N)`$ for length $`N`$. Counting translates of fixed lattice cells in the enlarged boxes, with complex coordinates counted twice, gives $`O_F(1)(N+1)^{O_F(1)}\exp(Ns)`$ possibilities over all derivatives and factors. Thus $`h_2(F)\le s`$. An affine change to independent signs gives the same finite word entropy because the additive quotient is torsion-free.

Take the real companion $`A_0`$ of the monic factor comprising all strictly contracting roots of $`F`$, with multiplicity. The unit constant term gives $`|\det A_0|=a=e^{-s}`$. For a cyclic vector $`b`$ set
```math
 K=\sum_{j\ge0}A_0^jbb^\mathsf T(A_0^j)^\mathsf T,\quad
 A=K^{-1/2}A_0K^{1/2},\quad u=K^{-1/2}b,\quad u_j=A^ju .
```
Stability and cyclicity give convergence and positive definiteness. The Gramian identities give
```math
 \sum_{j\ge0}u_ju_j^\mathsf T=I,\qquad AA^\mathsf T=I-uu^\mathsf T,\qquad
 \|u_j\|^2\le\|u\|^2=1-a^2=:\delta^2 .
```
The last equality follows by taking determinants and the inequality uses $`\|A\|\le1`$. Write $`v=u/\delta`$.

For $`w>0`$ set $`X=\sqrt w\sum_{j\ge0}u_j\epsilon_j`$ with independent uniform signs, and let $`X_N`$ be its first $`N`$ terms. Absolute convergence follows from stability. With $`Z`$ an independent standard Gaussian and $`\mathsf h`$ denoting differential entropy, we have
```math
 h_2(F)\ge s+\mathsf h(X+AZ)-\mathsf h(X+Z).
```
Indeed, put $`L(Y;D)=\mathsf h(Y+DZ)-\mathsf h(DZ)`$ for independent noise. The difference $`L(Y;A^{i+1})-L(Y;A^i)`$ increases weakly under convolution of $`Y`$ with independent noise. The larger covariance equals the smaller one plus the covariance of an independent Gaussian $`G`$. The entropy increase on adding $`G`$ equals its mutual information with the output, which decreases under subsequent independent convolution. In distribution $`X=X_i+A^iX'`$ with $`X'`$ an independent copy. The difference at $`X`$ thus dominates the difference at $`A^iX'`$, which equals $`L(X;A)-L(X;I)`$. Summing over $`0\le i<N`$ bounds $`L(X;A^N)-L(X;I)`$ below. Above, the same expression is at most $`\mathsf H(X_N)`$, since $`X+A^NZ`$ is a mixture of translates of $`A^N(X'+Z)`$ indexed by $`X_N`$. Reduction modulo $`F`$ determines $`X_N`$ because $`F(A)=0`$. Dividing by $`N`$ proves the inequality.

## Directional Fisher information

For $`a^2\le t\le1`$, set $`\Sigma_t=I+(t-1)vv^\mathsf T`$ and let $`Y=X+G_{\Sigma_t}`$, where $`G_D`$ denotes independent centered Gaussian noise of covariance $`D`$. Write $`J_v(Y)=\mathbb E[(v^\mathsf T\nabla\log p_Y(Y))^2]`$. The directional heat equation and integration by parts give $`\partial_t\mathsf h(Y)=J_v(Y)/2`$. Positive definite smoothing and bounded $`X`$ justify differentiation and integration by parts for each fixed matrix. Thus
```math
 h_2(F)\ge s-\tfrac12\int_{a^2}^1 J_v(X+G_{\Sigma_t})\,dt .
```

To bound the directional Fisher information, put $`x_j=\sqrt w u_j`$, $`y_j=\Sigma_t^{-1/2}x_j`$, $`b=w\delta^2/t`$ and $`a_j=v^\mathsf T x_j`$. Thus $`\sum_j a_j^2=w`$, $`\|y_j\|^2\le b`$ and $`\|\sum_j y_jy_j^\mathsf T\|\le w/t`$. Write $`Y=\sum_j\epsilon_j x_j+\Sigma_t^{1/2}Z`$. For a smooth compactly supported $`f`$, Gaussian integration by parts gives
```math
 \mathbb E\!\left[\big(v^\mathsf T Y+(w+t)v^\mathsf T\nabla\log p_Y(Y)\big)f(Y)\right]
 =\sum_j a_j\mathbb E[\epsilon_j f(Y)-D_{x_j}f(Y)] .
```
Here $`D_x`$ means the derivative in direction $`x`$. Symmetry under flipping the $`j`$th sign gives
```math
 \mathbb E[\epsilon_j f(Y)]
 =\tfrac12\mathbb E[\epsilon_j(f(Y)-f(Y-2\epsilon_j x_j))].
```
Move the translation to the Gaussian density conditional on the signs. The corresponding likelihood factor is $`\exp(-2\epsilon_j y_j^\mathsf T Z-2\|y_j\|^2)`$. Define the directional Hermite polynomials by $`\exp(r y^\mathsf T Z-r^2\|y\|^2/2)=\sum_{k\ge0}r^k H_k(y,Z)/k!`$. The constant term cancels in the difference. The linear term gives $`y_j^\mathsf T Z`$, exactly the Gaussian integration by parts expression for $`D_{x_j}f`$. The residual in the first display of this argument is therefore the conditional expectation given $`Y`$ of
```math
 R=\sum_{k\ge2}\frac{(-1)^{k+1}2^{k-1}}{k!}
       \sum_j a_j\epsilon_j^{k+1} H_k(y_j,Z).
```
The Gaussian generating function gives $`\mathbb E[H_k(y,Z)H_l(z,Z)]=\mathbf1_{k=l} k!(y^\mathsf T z)^k`$. Thus ranks are orthogonal, also after averaging the independent signs. When $`k`$ is even the signs eliminate the cross terms, and rank $`k`$ contributes at most $`4^{k-1}w b^k/k!`$ to $`\mathbb E R^2`$. When $`k`$ is odd and at least three, the signs drop out. The Gram matrix $`D=(y_i^\mathsf T y_j)_{ij}`$ has operator norm at most $`w/t`$, and its entrywise $`k`$th power has norm at most $`(w/t)b^{k-1}`$. Indeed, entrywise multiplication by $`D`$ is positive on positive semidefinite matrices, and sends the identity to a diagonal matrix at most $`bI`$. Apply this observation inductively on finite principal blocks. The odd rank contribution is thus at most $`4^{k-1}w^2 b^{k-1}/(tk!)`$. These estimates justify the infinite sums in squared mean, first truncating the indices (the squared coefficient tails $`\sum_{j>J}a_j^2`$ tend to zero), then summing the exponential series in rank.

The score residual on the left, divided by $`w+t`$, has second moment $`J_v(Y)-1/(w+t)`$. This follows from $`\mathbb E[(v^\mathsf T\nabla\log p_Y(Y))(v^\mathsf T Y)]=-1`$ and $`\mathbb E[(v^\mathsf T Y)^2]=w+t`$. Conditional Jensen now gives
```math
 J_v(Y)\le \frac1{w+t}+\frac{1}{(w+t)^2}
 \left[\frac w4(\cosh(4b)-1)
 +\frac{w^2}{t}\frac{\sinh(4b)-4b}{4b}\right].
```
Choose $`w=s^{-2/3}/2`$. Then $`t\ge49/50`$, $`w\ge10`$, and $`b\le (50/49)s^{1/3}<1/4`$. On $`0\le z\le1`$ the power series give $`\cosh z-1\le(3/5)z^2`$ and $`\sinh z-z\le z^3/5`$, by evaluating the positive-coefficient series at one. Therefore
```math
 J_v(Y)\le 2s^{2/3}+\left(\frac{12}{5w}+\frac{16}{5t}\right)b^2
 < 6s^{2/3}.
```
Since $`(1-a^2)/2\le s`$, integrating gives the claimed entropy bound. [Exact sign-flip and constant checks](verify_signed_entropy_bound.py).

## Excess factors in the signed gcd

Let $`P`$ be monic irreducible with $`0<m(P)\le1/250`$, and let $`G_1(P)`$ be the monic gcd of all its nonzero multiples with coefficients in $`\{-1,0,1\}`$. A binary word collision produces a monic unit multiple $`U`$. The bounded-digit estimate gives $`m(P)\le s=m(G_1(P))<5m(P)/2\le1/100`$. Binary words have identical collision partitions modulo $`P`$ and $`G_1(P)`$. Consequently the total logarithmic measure of all excess factors, counted with multiplicity, satisfies
```math
 0\le m(G_1(P))-m(P)\le 6\big(5m(P)/2\big)^{5/3}.
```

Choose an irreducible factor $`H`$ of $`U`$ of least positive logarithmic measure. Then $`m(H)\le m(P)`$ and $`G_1(H)`$ divides $`U`$. The entropy bound gives $`m(G_1(H))<2m(H)`$ since $`6s^{2/3}<3/10`$ in this range. Every positive-measure factor of that gcd has logarithmic measure at least $`m(H)`$. Hence its noncyclotomic part consists of one copy of $`H`$. The block constructions give two height-one polynomials presenting this gcd, or one height-one polynomial with a palindromic middle and exactly one further, nonreciprocal, noncyclotomic irreducible factor. A uniform positive lower bound on $`m(H)`$ itself remains open. [Bounded-digit estimates and finite gcd presentation](recovering-small-mahler-factors-from-bounded-digit-relations.md). [Single-polynomial construction](isolating-a-small-reciprocal-factor-in-an-almost-littlewood-polynomial.md).

## Forcing even degree and keeping the signed presentation

For every input with $`0<m(P)\le 1/250`$ there exists a monic irreducible reciprocal $`H`$ with $`0<m(H)\le m(P)`$ such that **simultaneously for every positive integer** $`k`$, the polynomial $`H(X^k)`$ is irreducible and is the sole noncyclotomic factor, simple, in the gcd of two height-one integer polynomials. Each root of $`H`$ has $`k`$ roots above it with the corresponding $`k`$th-root modulus, so the measure equals $`M(H)`$ at every level.

By multiplicativity, first take any irreducible factor of positive logarithmic measure if the input is reducible. Begin with a root $`\alpha`$ of the current irreducible $`R`$, of degree $`d`$ and logarithmic measure $`m`$. Apply either reduction whenever available.

1. If $`\alpha=\pm\beta^p`$ in $`\mathbb Q(\alpha)`$ for a prime $`p`$, replace it by $`\beta`$. It is integral and generates the same field since its signed power already does. Its degree stays $`d`$ and its logarithmic measure is $`m/p`$.
2. If the noncyclotomic part of $`G_1(R)`$ contains a factor beyond one copy of $`R`$, take such a factor. Writing $`s=m(G_1(R))\le1/100`$, we have $`6s^{2/3}<3/10`$, so $`m\ge h_2(G_1(R))\ge7s/10`$. The extra factor has positive logarithmic measure at most $`s-m\le3m/7`$. Its degree is at most $`C d\log(2d)`$ with absolute $`C`$, since the binary lattice collision gives a signed multiple of this degree. [Degree of the first signed multiple](recovering-small-mahler-factors-from-bounded-digit-relations.md).

An infinite descent would give $`m_j\le 2^{-j}m_0`$ and $`d_{j+1}\le C d_j\log(2d_j)`$. Inductively $`\log(2d_j)\le B(j+1)^2`$ for a sufficiently large $`B`$ depending on the initial degree and $`C`$, since the increment is at most $`\log(C B(j+1)^2)`$. Dobrowolski's bound gives $`m_j\gg (\log(2d_j))^{-3}\gg_B (j+1)^{-6}`$, a contradiction. [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401).

At termination the minimal polynomial $`H`$ is reciprocal by Smyth and its root admits no signed prime power representation in its field. Every $`H(X^k)`$ is then irreducible. Indeed at a step with $`\gamma^l=\alpha`$ of relative degree $`l`$, the norm of $`\gamma`$ to $`\mathbb Q(\alpha)`$ is $`(-1)^{l+1}\alpha`$. A $`p`$th power representation of $`\gamma`$ would yield a signed one for $`\alpha`$ by norms. Adjoining a $`p`$th root of $`\gamma`$ therefore has degree $`p`$, since a smaller degree $`r<p`$ would express $`\gamma^r`$ as a $`p`$th power by the norm and $`\gcd(r,p)=1`$. Induct on the prime factors of $`k`$ and use absolute degrees. [Power substitutions and the full parity reduction](forcing-even-degree-in-lehmers-problem.md).

The second reduction is also unavailable at termination. Take the two signed polynomials $`U,V`$ realizing $`G_1(H)`$. Substitution gives two signed polynomials $`U(X^k),V(X^k)`$ with gcd $`G_1(H)(X^k)`$, by Bézout after division by the gcd. Substitution in cyclotomic factors introduces only roots of unity. This proves the simultaneous assertion.
