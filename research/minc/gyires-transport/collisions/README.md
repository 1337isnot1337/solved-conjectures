# A mean-preserving path from a stable polynomial to its squarefree part

**Research on [Gyires's problem](https://github.com/1337isnot1337/solved-conjectures/issues/56), 12 December 2026.** Exact reduction and a sign obstruction. We do not deduce the permanent inequality. The [one-step argument](../deletion/README.md) preserves balance when the deleted coordinate has a binomial law. Here we can keep balance for the entire path, even at sparse inputs and for unequal roots. We have to control an integral in place of a deletion factor.

## Statement

Let $p$ be homogeneous of degree $n\ge1$ in $n$ variables, real stable with nonnegative coefficients. Normalize $p(\mathbf1)=1$ and assume that the random vector $K$ of exponents under its coefficients has mean $\mathbf1$. Call this balance. Write $`a_\alpha=[x^\alpha]p`$, $`c=a_{\mathbf1}`$,
```math
 V_i(\alpha)=\binom{\alpha_i}{2},\qquad
 p_\theta(x)=\sum_\alpha a_\alpha
        e^{-\langle\theta,V(\alpha)\rangle}x^\alpha,\qquad
 \theta\ge0.
```
A subscript $\theta$ on probabilities, covariances and expectations means the coefficient law after dividing by $`p_\theta(\mathbf1)`$. We do not rescale the variables.

Join two different indices if their covariance at zero is negative. Let $B$ range over the connected components. There is, for each $t\ge0$, **exactly one** nonnegative $\theta(t)$ satisfying
```math
 \mathbb E_{\theta(t)}K=\mathbf1,\qquad
 \sum_{i\in B}\theta_i(t)=t\lvert B\rvert
 \quad\text{for every }B.
 \tag{1}
```
The path is real analytic, starts at zero and has strictly positive coordinate derivatives. Every $`p_{\theta(t)}`$ is real stable. As $t\to\infty$,
```math
 p_{\theta(t)}\longrightarrow c x_1\cdots x_n,\qquad
 e^{-\theta_i(t)}=e^{-t}\bigl(\pi_i+O(e^{-t})\bigr).
 \tag{2}
```
Here $c\gt0$ and $\pi$ is explicit. Use the directed weights
```math
 h_{ij}=a_{\mathbf1+e_i-e_j}\quad (i\ne j),\qquad h_{ii}=0.
```
On each component, $\pi$ is the positive solution of
```math
 \pi_i\sum_j h_{ij}=\sum_j\pi_j h_{ji},\qquad
 \prod_{i\in B}\pi_i=1.
 \tag{3}
```
In particular $`\pi_i=1`$ for an isolated index. For an input $`p=\prod_i(Ax)_i`$ with $A$ doubly stochastic, $`2h_{ij}`$ is the permanent obtained by replacing column $j$ with column $i$.

## Stability and the derivative matrix

The operation defining $`p_\theta`$ preserves stability even without balance. For one variable $z$, let $`D=z\partial_z`$. For $b\ge0$, the operator $1+bD$ preserves stability. Fix the other variables in the open upper half-plane. The resulting nonconstant univariate polynomial $f$ has logarithmic derivative with negative imaginary part there, so this derivative cannot equal $-1/(bz)$ when $b\gt0$. The constant case is immediate. The transformation $f(z)\mapsto z^n f(-1/z)$ preserves stability and interchanges $D$ and $n-D$ under conjugation on polynomials of degree at most $n$. This proves the same assertion for $1-aD$ with $0\le a\lt 1/n$.

For small $\delta\gt0$, take positive $a,b$ with $ab=\delta$ and $b-a=\delta$. Both go to zero with $\delta$, and
```math
 (1-aD)(1+bD)=1-\delta D(D-1).
```
Take its $m$-th power with $`\delta=\theta_i/(2m)`$ and pass to the limit by closure of stability. The coefficient multipliers are exactly those required in variable $i$. The limiting polynomial is nonzero. Apply this in each variable. In particular the support does not change at finite parameter values.

Write
```math
 L_{ij}(\theta)=\mathop{\mathrm{Cov}}_\theta(K_i,V_j).
```
Its columns sum to zero and the Jacobian of the mean is $-L$. Even at unbalanced parameters all off-diagonal entries of $L$ are nonpositive. For $i\ne j$, use the [ternary determinant representation](../deletion/README.md#third-derivatives-keep-track-of-the-loss)
```math
 \frac{p_\theta(\mathbf1+u e_i+v e_j)}{p_\theta(\mathbf1)}
 =\det(I+u X_i+v X_j).
```
The two symmetric matrices are positive semidefinite since positive coordinate rays have no zero. A new representation for each pair suffices. Let $`m_j=\mathbb E_\theta K_j=\mathrm{tr}(X_j)`$. Differentiation gives
```math
 \begin{aligned}
 \mathop{\mathrm{Cov}}_\theta(K_i,K_j)&=-\mathrm{tr}(X_i X_j),
 \\ L_{ij}&=-\mathrm{tr}\bigl(X_i X_j(m_j I-X_j)\bigr).
 \end{aligned}
```
For the second formula differentiate half the normalized second derivative in variable $j$ with respect to $u$. With $`R=(I+u X_i)^{-1}`$ this quantity is
```math
 \tfrac12\bigl((\mathrm{tr}(R X_j))^2-\mathrm{tr}(R X_j R X_j)\bigr).
```

A coordinate of degree one is identically one under the original exponent law by balance. It stays so, and is isolated. Otherwise the marginal has degree at least two. The matrix $`X_j`$ then has rank at least two, so $`m_j I-X_j`$ is positive definite. In this case the two displayed covariances are negative on exactly the same edges, by diagonalizing $`X_j`$.

The covariance matrix of $K$ has row sums zero and nonpositive off-diagonals. Its kernel consists of vectors constant on its graph components, by the weighted sum of squared differences. The kernel is determined by the support alone, as it consists of the linear functionals constant on the support. Thus the components are always exactly $B$, with $`\sum_{i\in B} K_i=\lvert B\rvert`$ throughout. On each nonsingleton component $L$ has nonpositive off-diagonals, zero column sums and strongly connected negative entries.

## A unique increasing path

Any matrix with those last three properties has a one-dimensional right kernel generated by a strictly positive vector. Subtract a sufficiently small positive multiple of the matrix from the identity and apply Perron–Frobenius to the resulting irreducible column-stochastic matrix. Use this separately on each block of $L(\theta)$ and let $r(\theta)$ be the kernel vector whose entries sum to $\lvert B\rvert$ on $B$. Set it equal to one on singletons. It is analytic since the corresponding linear systems, with one redundant equation replaced by the sum on each block, are nonsingular.

Solve
```math
 \theta'=r(\theta),\qquad \theta(0)=0.
```
The solution exists for all positive time because the entries are increasing with derivatives bounded by $n$, and the systems stay nonsingular at all finite nonnegative parameters. Analyticity is local, also at zero by the same nonsingularity in a neighborhood. The mean has zero derivative, and the block sums give (1).

If two points satisfy (1), their difference belongs to the kernel of the average of $L$ on the segment between them. The off-diagonal sign and connectivity properties hold throughout the segment, hence for this average as well. The difference sums to zero on each block, so it vanishes. This also proves uniqueness without assuming that the points lie on a continuous path.

## Limit at the squarefree monomial

We use the [symmetric exchange property](https://arxiv.org/pdf/1902.03719#page=9) of the support. This follows from [Brändén and Huh, Proposition 2.2](https://arxiv.org/pdf/1902.03719#page=7) and their [characterization after Theorem 2.25](https://arxiv.org/pdf/1902.03719#page=22). If $\alpha,\beta$ are in the support and $`\alpha_i\gt\beta_i`$, some $j$ with $`\alpha_j\lt\beta_j`$ permits both $`\alpha-e_i+e_j`$ and $`\beta+e_i-e_j`$ in the support.

First $\mathbf1$ is in the support. One direct argument is to write $\mathbf1$ as a rational convex combination of support points, possible because this nonempty system has rational data. Among multisets of the resulting fixed size with this average, minimize the total squared Euclidean norms. If some entry is at least two, another point has value zero in that coordinate. Symmetric exchange between the two points strictly reduces the sum, a contradiction.

There are no arrows $i\to j$ with $`h_{ij}\gt0`$ across blocks. Within a nonsingleton block every nonempty proper subset $S$ has an outgoing arrow. Indeed $`\sum_{i\in S} K_i`$ has positive variance by the kernel description. Choose a support point $\alpha$ with sum on $S$ greater than $\lvert S\rvert$ and least distance in the sum norm to $\mathbf1$ among such points. Exchange with $\mathbf1$ at an $i\in S$ with $`\alpha_i\ge2`$. If $j$ were in $S$ the new first point would improve the minimum. Thus $j$ lies outside $S$ and the new second point supplies the arrow. This proves strong connectivity and the uniqueness in (3).

Write $`z_i=e^{-\theta_i}`$. In each block at least one $`z_i`$ goes to zero. In the limiting law every such index has $`K_i\le1`$, thus $`K_i=1`$ by balance. This law exists because the coefficients decrease and the central coefficient stays positive. If only some $`z_i`$ in a block went to zero, take an arrow $i\to j$ from the remaining indices to those going to zero. Its monomial would have positive limiting weight but $`K_j=0`$. This contradiction proves the first limit in (2).

For the rate on a nonsingleton block, fix all $z$ outside it as parameters. Put $`u=\max_{i\in B}z_i`$. In the unnormalized mean equations on this block the constant term vanishes, since zero collisions in the block force one occurrence of each index in it. The linear part in its variables is
```math
 L_B^* z_B+O\left(u\max_{j\notin B}z_j\right),\qquad
 (L_B^* z_B)_i=\sum_j(z_i h_{ij}-z_j h_{ji})
```
using zero for an empty maximum. The other terms are $O(u^2)$, because there are only finitely many monomials. Dividing by $u$ shows that every subsequential limit of $`z_B/u`$ is the positive kernel vector with maximum one. The product in the block is $e^{-t\lvert B\rvert}$, so $`e^t z_B\to\pi_B`$. This holds in every block. Reinsert these bounds in the mean equations. Then $`L_B^*(e^t z_B)=O(e^{-t})`$. Inverting on the subspace of vectors of sum zero shows that $`e^t z_B`$ differs from a scalar multiple of $`\pi_B`$ by $O(e^{-t})$. The product constraint makes that scalar $1+O(e^{-t})$. This proves (2).

## The collision integral for Gyires

Set $`N(p)=\sum_\alpha\alpha!a_\alpha^2`$, where the factorial of a vector is the product of its coordinate factorials. Define
```math
 Q_t(\alpha)=\frac{\alpha!a_\alpha^2 e^{-2\langle\theta(t),V(\alpha)\rangle}}
                   {N(p_{\theta(t)})}.
```
Integrating the logarithmic derivative and using (2) gives the exact identity
```math
 \log\frac{N(p)}{c^2}=
 2\int_0^\infty \sum_i r_i(\theta(t))\,\mathbb E_{Q_t} V_i\,dt .
 \tag{4}
```
For the flat polynomial $`p^0=(\sum_i x_i/n)^n`$, the path is $`\theta_i=t`$ by symmetry. Here $`N(p^0)=c^0=d_n=n!/n^n`$. For $`p=\prod_i(Ax)_i`$, one has $N(p)=\mathop{\mathrm{per}}(AA^T)$ by Gaussian pairing and $c=\mathop{\mathrm{per}}A$. Consequently bounding the integral by the flat one is equivalent to the strong Gram inequality in this order. Its two orders imply the survey inequality by [Cauchy–Schwarz](../AUDIT.md). This reduction has no regularity assumption. The mean preserved in (1) is for the coefficient law. The squared law $`Q_t`$ need not have that mean.

## Failure of a pointwise comparison

Even when the input is a product of row forms, one cannot prove (4) bounded by its flat value by comparing the integrands at every time. Take
```math
 p=2^{-n}\prod_{i=1}^n (x_i+x_{i+1})
```
with indices cyclic and $n\ge4$. Again $`\theta_i=t`$. Write $z=e^{-2t}$. The central coefficient is twice $2^{-n}$. Any noncentral choice of terms gives a binary cyclic word with a nonempty even number of changes. The changed positions are the doubled and missing labels in alternating order. The exponent vector determines the word uniquely, since the direction of each change is known. Thus
```math
 \frac{N(p_{\theta(t)})}{c^2}
 =1+\tfrac12\sum_{m\ge1}\binom n{2m}2^m z^m.
```
For the flat input the corresponding expression is
```math
 \sum_\alpha\frac{z^{\sum_i V_i(\alpha)}}{\alpha!}
 =1+\binom n2 z+\tfrac32\binom n4 z^2+O(z^3).
```
Here the sum runs over degree $n$. The quadratic term comes from choosing two doubled and two missing labels. The cycle expression has the same linear coefficient but quadratic coefficient $2\binom n4$. Its logarithmic derivative with respect to $\log z$ is larger for sufficiently small positive $z$. That derivative is exactly the expected total number of collisions under the squared law. The pointwise upper bound therefore fails at late times.

## Checks and sources

This is a structural reduction of [#56](https://github.com/1337isnot1337/solved-conjectures/issues/56), with the [same problem and historical scope](../AUDIT.md). Compare the coordinate-layer and balancing operations in [Goyal's work](https://github.com/dvgyl/math-and-theory/blob/8f1442ce2683f482365437b1ab0910f1e9a2a0d9/papers/mathematics/gyires/paper.tex#L5607-L5626). The simultaneous quadratic weights here are determined by the mean equations. A bounded follow-up search on Gyires, mean preservation, attenuation of stable and Lorentzian polynomials, and collision weights did not locate the path theorem. No priority claim.

Run `python3 check.py` here for rational tests of the derivative matrix, the balance equations in disconnected examples and the cycle expansion. The general proofs are written. There has been no independent review or Lean verification.
