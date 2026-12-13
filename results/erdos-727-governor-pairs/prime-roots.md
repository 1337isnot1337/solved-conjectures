# Decorrelation for roots of an ergodic transformation

This lemma supplies the ergodic step in the [prime-slope theorem](stable-slopes.md). The roots can act on different factors of the same system. No commutation between different roots is assumed.

Let $`(X,\mu,T)`$ be an ergodic invertible probability system on a standard space. Transformations also denote their actions on functions by composition. Use $`Z_s`$ for the Host–Kra factor of order $`s`$, where $`Z_1`$ is the Kronecker factor. Write $`P`$ for conditional expectation on the rational Kronecker factor, the closed span of eigenfunctions with root-of-unity eigenvalues. For a bounded sequence $`b`$ set

```math
\mathcal L(b)=
\limsup_{w\to\infty}\limsup_{N\to\infty}
\left|\frac{\sum_{n\le N,\ (n,W)=1} b(n)/n}
{\sum_{n\le N,\ (n,W)=1}1/n}\right|,
\qquad W=\prod_{\ell\le w,\ \ell\ \mathrm{prime}}\ell .
```

The absolute value is **outside** the average. We use the same proof for any such family of averages that kills each fixed irrational linear phase. Here this property follows from a geometric sum in each residue class modulo fixed $`W`$ and partial summation.

## Lemma

Fix $`s,r\ge1`$ and nonzero integers $`c_1,\ldots,c_r`$. For each index $`v`$ let $`p_{1,v},\ldots,p_{r,v}`$ be distinct primes with minimum tending to infinity. Let $`\mathcal A_{i,v}`$ be invariant factors on which invertible measure-preserving transformations $`R_{i,v}`$ satisfy

```math
R_{i,v}^{p_{i,v}}=T|_{\mathcal A_{i,v}}.
```

Suppose $`f_{i,v}`$ are bounded by one, measurable in their respective factors, and converge in $`L^2(X)`$ to $`f_i\in L^\infty(Z_s)`$. Then

```math
\lim_{v\to\infty}\mathcal L\left(
n\mapsto
\int \prod_{i=1}^r R_{i,v}^{c_i n} f_{i,v}\,d\mu
-
\int \prod_{i=1}^r R_{i,v}^{c_i n} P f_{i,v}\,d\mu
\right)=0. \tag{1}
```

The fixed-system convergence assumption matters. Individual functions on unrelated systems could choose their frequencies as the primes change.

## Structural facts

We use [Host and Kra, *Nonconventional ergodic averages and nilmanifolds*](https://annals.math.princeton.edu/wp-content/uploads/annals-v161-n1-p08.pdf), specifically Lemmas 4.3 and 4.5, Propositions 4.6 and 6.3, and Theorem 10.1. Here is how these inputs enter.

1. For an invariant factor $`\mathcal A`$, projection to $`Z_j(X)`$ on $`\mathcal A`$-measurable functions coincides with projection to $`Z_j(\mathcal A)`$. Indeed the latter factor is contained in $`Z_j(X)`$, and the perpendicular remainder has zero seminorm of order $`j+1`$ both on the factor and on $`X`$. The analogous assertion for $`P`$ follows by projecting onto individual eigenvalues.
2. For $`s\ge2`$, $`Z_s`$ is a compact abelian group extension of $`Z_{s-1}`$. Its vertical Fourier spaces consist of functions of the form $`b(y)\chi(u)`$, where $`y`$ is the base point, $`u`$ the group coordinate and $`\chi`$ a character. If $`g`$ belongs to one such space, then $`(T^a g)\overline{T^b g}`$ lies on the base for all integers $`a,b`$. The trivial space is the base, and every other space is orthogonal to $`Z_1`$.
3. These individual Fourier projections preserve every invariant factor $`\mathcal A`$ on functions in $`Z_s(\mathcal A)`$. To see this, take a unit-modulus character function $`u_0`$ of the vertical coordinate on the factor. Its ratio $`(T u_0)\overline{u_0}`$ lies on $`Z_{s-1}(X)`$ by item 1. For every vertical translation $`V`$ on $`Z_s(X)`$, the ratio $`(V u_0)\overline{u_0}`$ is $`T`$-invariant because $`V`$ commutes with $`T`$ and fixes the base. It is constant by ergodicity. Thus $`u_0`$ belongs to a single vertical Fourier space upstairs. Distinct characters downstairs land in distinct spaces, since the conditional expectation of their quotient on the upstairs base vanishes by item 1. Multiplication by base functions and Fourier expansion prove the assertion.
4. Each $`Z_s`$ is an inverse limit of ergodic nilsystems. Each of these finite-dimensional systems has finite rational spectrum. Indeed its finitely many connected components are permuted cyclically and the return map is totally ergodic there, by [Frantzikinakis and Zorin-Kranich, Lemma 2.2](https://arxiv.org/abs/1302.5571).

In particular, if $`g\in L^\infty(Z_s)`$ is orthogonal to $`Z_1`$, then

```math
\lim_{H\to\infty}
\frac1{H^2}\sum_{a,b=1}^{H}
\|P((T^a g)\overline{T^b g})\|_2=0. \tag{2}
```

First approximate $`g`$ in $`L^2`$ by its conditional expectations on the nilsystems of item 4. They are uniformly bounded and orthogonal to all eigenfunctions on those systems. For one such approximation only finitely many rational eigenfunctions occur in the projection of the product, even when the projection is taken on $`X`$, by item 1. Against each such eigenfunction $`\psi`$ the coefficient in absolute value is

```math
|\langle T^{a-b}g,g\psi\rangle|.
```

Here $`g`$ denotes the approximation. The mean square tends to zero by the spectral theorem, since $`g`$ has continuous spectral measure. Equivalently, integrate the squared normalized geometric sum against the two spectral variables and use the absence of diagonal mass. The approximation error in the product is uniformly small in $`L^2`$ by boundedness. This proves (2), including for systems with infinitely many rational eigenvalues.

## The Kronecker case

Project the inputs to $`Z_s`$ first. This changes (1) by $`o(1)`$ by item 1, convergence and the telescoping bound for products of bounded functions. The rational projections are unchanged.

For $`s=1`$, approximate each limit by a fixed finite sum of eigenfunctions and use the corresponding spectral truncation of each input. Spectral projections preserve the factors. One can take the approximations bounded by one by convolution on the compact Kronecker group with nonnegative trigonometric polynomial kernels of mass one approximating the identity. Such kernels exist by approximating the square roots of continuous approximate identities by trigonometric polynomials and normalizing their squared moduli. Since the operators are contractions, the errors for the varying inputs are eventually as small as desired.

Fix a term with input eigenvalues $`e(\alpha_i)`$, using $`e(t)=\exp(2\pi i t)`$. Omit zero terms. Each $`R_{i,v}`$ commutes with $`T`$ on its own factor and the eigenspaces are one-dimensional. Its eigenvalue on this term is $`e((\alpha_i+m_i)/p_{i,v})`$ for some integer $`m_i`$. If any $`\alpha_i`$ is irrational, then

```math
\sum_i c_i(\alpha_i+m_i)/p_{i,v}
```

is irrational for all sufficiently large $`v`$. Indeed expand the images of the $`c_i\alpha_i`$ in a basis for their finite-dimensional span in $`\mathbb R/\mathbb Q`$ over $`\mathbb Q`$. Clear fixed denominators. For any coordinate with some nonzero coefficient, rationality would give $`\sum_i b_i/p_{i,v}=0`$ with fixed integers $`b_i`$, not all zero. Multiplying by the product and reducing modulo each prime forces $`p_{i,v}\mid b_i`$, impossible eventually. Thus the average kills the term. The all-rational terms cancel between the two products. This proves (1) for $`s=1`$.

## Induction

Suppose $`s\ge2`$. After projection to $`Z_s`$, make bounded finite Fourier approximations in the vertical coordinate, using fixed kernels as in the Kronecker case. These are valid in all the varying factors by item 3. Each individual mode is bounded by one and converges in $`L^2`$ to the corresponding mode of the limit.

The term with every vertical character trivial is covered by induction. In any other term choose an index $`i_0`$ with nontrivial character. The rational product vanishes. Write $`g_{i,v}`$ for the chosen modes, $`g_i`$ for their limits, and abbreviate $`R_{i,v}`$ to $`R_i`$. By invariance under $`T`$ and commutation on each factor, the integral can be averaged over a common shift $`1\le a\le H`$ of all inputs. Cauchy–Schwarz on the probability space of $`x,n`$ gives

```math
\begin{aligned}
&\left|\mathbb E_n\int\prod_i R_i^{c_i n}g_{i,v}\,d\mu\right|^2
\\&\quad\le \frac1{H^2}\sum_{a,b=1}^H
\left|\mathbb E_n\int\prod_i R_i^{c_i n}
  \big((T^a g_{i,v})\overline{T^b g_{i,v}}\big)\,d\mu\right|.
\end{aligned}
```

Here the average is the normalized one in $`\mathcal L`$ at finite $`w,N`$. The common shifts $`a,b`$ do not involve the primes. Each differentiated input converges to a function on $`Z_{s-1}`$ by item 2. Take the indicated upper limits in $`N,w`$ and then in $`v`$, keeping $`H`$ fixed. Induction replaces all the differentiated inputs by their rational projections. Each resulting term is bounded by the $`L^2`$ norm of the projected input at $`i_0`$. Passing to the limit in that norm and then letting $`H\to\infty`$ gives zero by (2). Removing the finite Fourier approximations proves the lemma.
