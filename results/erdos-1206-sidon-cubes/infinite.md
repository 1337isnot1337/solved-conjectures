# One Sidon set of cubes at every scale

**Theorem.** There exists a single set $`A`$ of positive integers such that all sums $`a^3+b^3`$ for $`a,b\in A`$, $`a\le b`$, are distinct, and for every sufficiently large $`x`$,

```math
|A\cap[x,2x)|\gg
 \frac{x^{8/9}}{(\log x)^{5/3}(\log\log x)^{2/3}}.
```

The argument below first proves the estimate for dyadic $`x`$ and then deals with arbitrary $`x`$. This is a partial result toward [Erdős #1206](https://www.erdosproblems.com/1206). The question asks for linear growth.

We use two kinds of randomness. A single affine map to the circle rules out collisions with an isolated small root. Independent choices then make deletion affordable, including for collisions between widely separated blocks. We will delete only the largest root of each collision.

## 1. A common phase for all scales

Write $`B_j=[2^j,2^{j+1})\cap\mathbb N`$ and $`i(n)=\lfloor\log_2 n\rfloor`$. We ignore all blocks before a fixed sufficiently large index. Set

```math
I_j=[1/\log(j+1),1/\log j),\qquad
w_j=|I_j|\asymp\frac1{j(\log j)^2}.
```

These adjacent intervals lie in $`(0,1/4)`$ and their lengths decrease, by convexity of $`1/\log t`$. Take independent uniform $`\alpha,\beta\in\mathbb R/\mathbb Z`$ and retain $`n`$ provisionally if

```math
\theta_n=\{\alpha n^3+\beta\}\in I_{i(n)}.
```

Two different phases are independent uniform variables. The matrix with rows $`(n^3,1)`$ and $`(m^3,1)`$ has nonzero determinant, hence induces a surjective homomorphism of the two-torus, preserving Haar measure. Thus the count in either half of $`B_j`$ has expectation $`2^{j-1}w_j`$ and variance at most that expectation. Chebyshev and Borel–Cantelli give at least $`2^{j-2}w_j`$ provisional roots in each half eventually, almost surely.

A nontrivial equality, after ordering, has the form

```math
a^3+d^3=b^3+c^3,\qquad a\lt b\le c\lt d.
```

Indeed, a shared root would cancel, and only the extreme pair can balance the other pair. If all four roots are provisional, the equality holds for the sums of their phases as real numbers since both sums are below one. In particular

```math
\theta_a-\theta_b=\theta_c-\theta_d.
```

Since $`c\ge 2^{-1/3}d`$, the two largest indices differ by at most one. The right side is strictly below $`2w_{i(c)}`$. If $`i(b)-i(a)\ge3`$, two full intervening intervals on the left have combined length at least $`2w_{i(c)}`$. This contradiction gives

```math
i(b)-i(a)\le 2,\qquad a\ge b/8.
```

## 2. A bound for short frequency relations

Fix $`X=2^j`$. Let $`\mathcal E_j`$ consist of the ordered collisions with four distinct roots, $`d\in B_j`$ and $`a\ge b/8`$, before any selection. For $`e=(a,b,c,d)`$ put $`q_e=(X/b)^{2/9}`$. For each such edge and for the total weight we have

```math
q_e\le X^{2/27},\qquad
\sum_{e\in\mathcal E_j}q_e\ll X^{4/3}j^4.
```

The first bound follows from $`b^3\gt d^2`$. For the second, split according to the dyadic block of $`b`$ and use the [two-small-root estimate](two-small-roots.md). On $`b\le Y\le X`$ the count is $`O(Y^{4/3}j^4)`$. The block $`X\le b\lt2X`$ is covered by the same proposition with $`Y=2X`$. The weighted sum is geometric since $`4/3\gt2/9`$.

For any fixed $`C`$, integers $`h_1,h_2,h_3`$ of magnitude at most $`j^C`$, not all zero, and any integer $`T`$, we claim

```math
\#\{e\in\mathcal E_j:h_1 a^3+h_2 b^3+h_3 c^3=T\}
 \ll_{\epsilon,C} X^{1+\epsilon}.
```

First, fixing any one root leaves $`O_\epsilon(X^{1+\epsilon})`$ collisions. Choose its partner in the cubic sum and use that $`x^3+y^3=m\gt0`$ has at most $`2\tau(m)`$ ordered positive solutions. The sum $`x+y`$ divides $`m`$ and determines the product. Similarly fixing any two distinct roots leaves $`O_\epsilon(X^\epsilon)`$ completions, since a nonzero difference of cubes is handled by fixing a divisor $`x-y`$ instead. These statements include the finitely many choices of positions.

This proves the claim with one nonzero coefficient. With at least two, hold the third variable fixed and solve $`u x^3+v y^3=t`$ with $`uv\ne0`$. If $`t=0`$, there is at most one choice of the fixed variable producing this case when its coefficient is nonzero. That choice allows $`O(X)`$ pairs. If its coefficient is zero and $`T=0`$, the ratio $`x/y`$ is fixed and there are $`O(X)`$ possible pairs, each with $`O_\epsilon(X^\epsilon)`$ completions by the two-root bound.

For $`t\ne0`$ there are $`O_{\epsilon,C}(X^\epsilon)`$ pairs uniformly. Here is a justification of uniformity. We may assume $`|t|\ll j^C X^3`$. Let $`r`$ be the real cube root of $`u^2v`$. If it is rational, it is an integer. Then $`ux+ry`$ divides $`u^2t`$, and fixing that nonzero divisor leaves a quadratic equation with at most two solutions. Otherwise $`K=\mathbb Q(r)`$ is a cubic field with one real embedding and one pair of complex embeddings. The algebraic integer $`ux+ry`$ has norm $`u^2t`$. Its principal ideal divides $`(u^2t)`$ in the ring of integers. There are $`O_\epsilon(X^\epsilon)`$ such ideal divisors by unique factorization of ideals, as each rational prime has at most three prime ideals above it and ramification indices at most three.

For a fixed ideal, generators from our pairs differ by units. Every conjugate has absolute value at most $`H=5j^C X`$, so the absolute value at the real embedding is between $`H^{-2}`$ and $`H`$. Distinct real absolute values of generators are separated by an absolute factor greater than one. Indeed a unit with real absolute value between one and two has its other two conjugates of absolute value at most one. Its monic integral characteristic polynomial has degree three and bounded coefficients, giving just finitely many such values across all these fields. Each absolute value permits at most two signs, and each generator recovers the pair by irrationality. This costs $`O(\log H)`$, absorbed by starting with a smaller $`\epsilon`$. Summing over the held variable and recovering $`d`$ proves the claim.

## 3. A simultaneous count after the phase selection

Every index appearing in $`\mathcal E_j`$ is between $`j/2`$ and $`j`$ for large $`j`$ since $`a\ge b/8`$ and $`b\gt X^{2/3}`$. All corresponding interval widths are comparable to $`w_j`$.

For each such interval use a trigonometric polynomial $`P_i`$ of degree at most $`j^3`$ which majorizes its indicator, is between zero and two, and has integral $`O(w_j)`$. For example, enlarge the interval by its length at each end, convolve its indicator with the Fejér kernel of order $`j^3`$, and double the result. The kernel has integral one and mass $`O(1/(j^3 w_i))=o(1)`$ outside distance $`w_i`$ from zero, by the squared sine formula.

Consider the nonnegative majorant

```math
S_j=\sum_{e\in\mathcal E_j} q_e P_e,\qquad
P_e=P_{i(a)}(\theta_a)P_{i(b)}(\theta_b)P_{i(c)}(\theta_c).
```

We may omit the phase test on $`d`$ in an upper bound. Each Fourier term of $`P_e`$ on the two-torus has frequency

```math
(h_1a^3+h_2b^3+h_3c^3,\ h_1+h_2+h_3),\qquad |h_i|\le j^3.
```

Except for $`O_\epsilon(X^{1+\epsilon})`$ edges, no nonzero triple contributes to the constant coefficient, by Section 2 with $`T=0`$. Powers of $`j`$ are absorbed in $`X^\epsilon`$ throughout. Outside this exception the mean is $`O(w_j^3)`$. Consequently

```math
\mathbb E S_j\ll X^{4/3}j^4 w_j^3+O_\epsilon(X^{1+2/27+\epsilon}).
```

For fixed $`e`$, the covariance with $`P_f`$ vanishes unless the two polynomials have a common nonzero frequency, by orthogonality and reality. For any frequency from $`e`$, the first coordinate alone bounds the number of possible $`f`$ by $`O_\epsilon(X^{1+\epsilon})`$, using Section 2 and summing over all nonzero triples for $`f`$. There are only polynomially many frequencies in $`j`$ for $`e`$, and all the polynomials are bounded by eight. Therefore

```math
\mathop{\mathrm{Var}} S_j
 \ll_\epsilon \left(\sum_e q_e\right) X^{1+2/27+\epsilon}
 \ll_\epsilon X^{4/3+1+2/27+2\epsilon}.
```

The exponent is strictly below $`8/3`$ for small enough $`\epsilon`$. By Chebyshev at threshold $`X^{4/3}j^4w_j^3`$, the failure probabilities are summable over $`j`$. Fix a single pair $`(\alpha,\beta)`$ giving both the half-block sizes of Section 1 and, eventually,

```math
\sum_{\substack{e\in\mathcal E_j\\\text{all four roots provisional}}} q_e
 \le S_j\ll X^{4/3}j^4 w_j^3.
```

## 4. Independent thinning and deletion

Independently keep each provisional $`n\in B_i`$ with probability

```math
p_n=\eta n^{-1/9}L_i,\qquad L_i=i^{-4/3}w_i^{-2/3},
```

for a sufficiently small fixed $`\eta\gt0`$. These are at most one for large indices. Write

```math
M_j=X^{8/9}L_jw_j
     \asymp X^{8/9} j^{-5/3}(\log j)^{-2/3}.
```

Each half of $`B_j`$ has expected size at least $`c_0\eta M_j`$ for an absolute $`c_0\gt0`$. Its variance is at most its mean, so almost surely each half has at least $`c_0\eta M_j/2`$ roots eventually.

Let $`Z_j`$ count surviving four-distinct-root collisions with largest root in $`B_j`$. For each such edge the product of the four probabilities is at most $`C\eta^4 X^{-4/9} L_j^4 q_e`$, since $`c,d`$ are comparable to $`X`$, $`a,b`$ are comparable to each other, and $`L_i\asymp L_j`$ for all four indices. Section 3 gives

```math
\mathbb E Z_j\ll\eta^4 X^{8/9} L_j^4 j^4 w_j^3
 =\eta^4 M_j.
```

For concentration, disjoint edges are independent. Each edge shares at least two roots with $`O_\epsilon(X^\epsilon)`$ edges and one root with at most $`O_\epsilon(X^{1+\epsilon})`$, by Section 2. In the latter case, with exactly one root shared, at least three of the seven roots are at least $`X/2`$, and the remaining four are at least $`X^{2/3}/8`$. Since $`L_i`$ is bounded, the joint probability is $`O(X^{-3/9-8/27})`$. Including the diagonal in the first class gives

```math
\mathop{\mathrm{Var}} Z_j
 \ll_\epsilon X^{4/3+\epsilon}
  +X^{4/3+1-17/27+\epsilon}
 \ll_\epsilon X^{46/27+\epsilon}.
```

This is a power below $`M_j^2`$ for small $`\epsilon`$. Choose $`\eta`$ so that the mean is at most $`c_0\eta M_j/16`$ eventually. Chebyshev and Borel–Cantelli give $`Z_j\le c_0\eta M_j/8`$ eventually, almost surely.

For repeated middle roots, $`a^3+d^3=2b^3`$ allows $`O_\epsilon(X^{1+\epsilon})`$ triples by the divisor argument. Both $`b,d`$ are comparable to $`X`$. The expected surviving count is $`O_\epsilon(X^{7/9+\epsilon})`$, so Markov and Borel–Cantelli bound it by $`c_0\eta M_j/8`$ eventually.

Fix a realization satisfying all these conclusions. Delete the largest root of every surviving collision. At most $`c_0\eta M_j/4`$ roots are deleted from $`B_j`$ for all large $`j`$. This leaves at least $`c_0\eta M_j/4`$ in each half. No collision can be created by deletion. For any $`x\in[X,2X)`$, the interval $`[x,2x)`$ contains the second half of $`B_j`$ if $`x\le 3X/2`$, and otherwise the first half of $`B_{j+1}`$. This proves the theorem.
