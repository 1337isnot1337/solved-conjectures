# Lower bound from a cut

Use the [notation of the proof](README.md). The input is the cut estimate in [L. Eriksson, Theorem 4(a), v1](https://airr.science/papers/ARR-2026-5P2KW45T778HQAJN/versions/v1/). We give the entropy derivation below to specify its hypotheses. For a set of $k$ rows, $`0<k<n`$, let $s_j$ be the sum of those rows in column $j$. Then

```math
2\log M\ \ge\ \frac{n-1}{k(n-k)}
   \sum_j (s_j-k/n)^2.
\tag{4}
```

The same is true for a set of columns, by transposition.

## Applying the estimate

Take a nonconstant reduced vector $x$, with $k$ ones, $l$ zeros and the other coordinates all equal. Write

```math
a=\frac{k(n-t)}{(n-k)t},\qquad
b=\frac{lt}{(n-l)(n-t)}.
```

On the $k$ rows with $x_i=1$ the column sums are $s_j=k y_j/t$. Substitution in (4) gives $`2\log M\ge (1-1/n)a\rho_y`$. Using the $l$ rows with $x_i=0$ gives the same inequality with $b$. An empty group contributes zero.

If $x$ is binary then $`a=b=\rho_x=1`$. Otherwise $`a,b<1`$, and, from the variance of the $n-k-l$ Bernoulli variables with common parameter $`(t-k)/(n-k-l)`$,

```math
\frac1{1-\rho_x}
=\frac{V(n-k-l)}{(t-k)(n-t-l)}
=\frac1{1-a}+\frac1{1-b}-1.
```

Consequently $`\max(a,b)\ge\rho_x/(2-\rho_x)`$. Applying this also to the column vector $y$ yields

```math
2\log M\ge \left(1-\frac1n\right)
 \frac{Q}{2-\max(\rho_x,\rho_y)}
 \ge \frac{15Q}{16(2-\sqrt Q)}.
```

Here we used $`n\ge16`$.

## Entropy derivation of (4)

For a doubly stochastic matrix $B$, write $I(B)$ for the sum of its row entropies minus the maximum entropy of a random permutation with marginals $B$. Use natural logarithms and $`0\log0=0`$. A law on permutations with these marginals exists by the Birkhoff–von Neumann theorem. The log-sum inequality applied to the weights $`\prod_i A_{i,\sigma(i)}`$ gives $`\log\mathop{\mathrm{per}} A\ge-I(A)`$.

By [Sra's pair-averaging theorem, Theorem 2.1](https://suvrit.github.io/papers/gurvits-lower/gurvits-lower-v1.pdf), replacing the selected rows by their common average, and separately averaging the remaining rows, can only increase $I$. This follows by pair averaging within each group, or by passage to the limit. The maximum entropy as a function of the marginals is continuous on the marginal polytope. Indeed compactness gives upper semicontinuity, and mixing an optimizer with a feasible law in the direction of a nearby point gives lower semicontinuity. A ray from the fixed point in any feasible direction reaches a nonincident facet at a distance bounded below uniformly in the direction.

For the averaged matrix, a permutation first selects a $k$-subset of columns with inclusion probabilities $s$, then orders both parts. Uniform conditional orders attain maximum entropy. Writing $H(s)$ for the maximum subset entropy, $h_2$ for binary entropy and $`F(s)=H(s)-\sum_i h_2(s_i)`$, subtracting the flat case therefore gives

```math
\log M\ge F(s)-F((k/n)\mathbf1).
```

In the relative interior, the maximizing subset law is proportional to the product of positive weights $`\lambda_i`$ over the subset. This follows by Lagrange multipliers because there is a full-support feasible law, and mixing toward it rules out a zero probability at the maximum. The covariance of subset indicators is positive definite on the zero-sum subspace since only a constant vector has constant sum over all $k$-subsets. Hence the log-weights, fixed to have sum zero, vary smoothly there. Differentiating entropy gives

```math
dF=\sum_i\left(\log\frac{s_i}{1-s_i}-\log\lambda_i\right)ds_i.
```

For coordinates $i,j$ let $a,b,c$ be the elementary symmetric functions of degrees $k-2,k-1,k$ of the remaining weights, using zero outside the valid range. Write

```math
Z=c+(\lambda_i+\lambda_j)b+\lambda_i\lambda_j a,\quad
u=\frac{\lambda_i b}Z,\quad v=\frac{\lambda_j b}Z,\quad D=1-\frac{ac}{b^2}.
```

Then $s_i-s_j=u-v$, and Newton's inequalities on the remaining $n-2$ weights give $`D\ge(n-1)/(k(n-k))`$, also immediate at $k=1,n-1$. If $`s_i\ge s_j`$, subtracting the two coefficients in $dF$ gives

```math
\log\frac{(b+\lambda_j a)(c+\lambda_i b)}
          {(b+\lambda_i a)(c+\lambda_j b)}
=\log\frac{1-Dv}{1-Du}
\ge D(s_i-s_j).
```

Thus the function obtained by subtracting $`(n-1)\sum s_j^2/(2k(n-k))`$ from $F$ cannot increase on averaging a pair. Equalizing the coordinates proves (4), with the boundary following by continuity.
