# A path representation for the tilted coefficients

Take the notation and recurrence in [the finite calculation](FINITE.md). Let $`s`$ be real and set $`z=e^s`$. Give each matching $`T`$ of the path with vertices $`1,\ldots,n`$ mass

```math
 \frac{1}{F_n(z)}\prod_{k\in T} w_k(z),
```

where an edge is indexed by its smaller endpoint. The recurrence by the last vertex proves normalization. Given $`T`$, place independent digits $`X_k`$ on its edges with $`\Pr(X_k=2h+1)=z^{2h+1}/w_k(z)`$ for $`0\le h\lt k`$. Then $`L=\sum_{k\in T}X_k`$ has law

```math
 \Pr(L=i)=a_{n,i}z^i/F_n(z).
```

Its parity is the parity of $`|T|`$. To prove the strict step-two determinant inequality at $`i`$ it suffices to make $`2\Pr(L=i)\gt \Pr(L=i-2)+\Pr(L=i+2)`$, by the arithmetic and geometric means inequality. Fourier inversion turns this into positivity of

```math
 \int_0^\pi \sin^2\theta\,\Re\mathbb E e^{\mathrm i\theta(L-i)}\,d\theta.
```

Alternatively, one can condition on the matching parity appropriate for $`i`$ and integrate over $`[0,\pi/2]`$ by reflection. Our imaginary unit is $`\mathrm i`$.

## One edge

Use $`a_k`$ without a row index for the digit mean and $`v_k`$ for its variance. Logarithmic differentiation gives

```math
 a_k=k+k\coth(ks)-\coth s,\qquad
 v_k=b-k^2/\sinh^2(ks),\qquad b=1/\sinh^2s.
```

At zero the values by continuity are $`k`$ and $`(k^2-1)/3`$. The variance increases with $`k`$, and $`v_k/(k^2-1)`$ decreases for $`k\ge2`$ and is at most $`1/3`$. Indeed for $`s\ne0`$ the function $`f(x)=x/\sinh^2(s\sqrt x)`$ decreases and is convex. With $`y=|s|\sqrt x`$, its logarithmic derivative is $`(1-y\coth y)/x`$ and

```math
 2x^2(\log f)''=y\coth y+y^2/\sinh^2 y-2\ge0.
```

Multiply by $`\sinh^2 y`$ and expand $`y\sinh(2y)/2+y^2-\cosh(2y)+1`$ to see the sign term by term. Now $`v_k=f(1)-f(k^2)`$, and $`f'(0)=-1/3`$ by expansion.

The fourth central moment satisfies

```math
 \mathbb E(X_k-a_k)^4=v_k''+3v_k^2\le4v_k+9v_k^2,
```

where primes denote differentiation in $`s`$ in this display. The equality follows by differentiating the log moment generating function four times at zero. For the inequality write $`c=k^2/\sinh^2(ks)`$. Then

```math
 v_k''=4v_k+6v_k^2+4c(3v_k-(k^2-1)).
```

This gives $`\mathbb E|X_k-a_k|^3\le v_k\sqrt{4+9v_k}`$ by Cauchy–Schwarz, also at $`s=0`$ by continuity.

**Characteristic function bound.** For $`0\le\theta\le\pi/2`$,

```math
 |\mathbb E e^{\mathrm i\theta X_k}|^2\le(1+v_k\sin^2\theta)^{-1}.
```

First, with the limiting interpretation at zero,

```math
 S_k=\left(\frac{\sin(k\theta)}{k\sin\theta}\right)^2
 \le\frac{1}{1+(k^2-1)\sin^2\theta/3}.
```

For $`k\theta\lt \pi`$ integrate $`\cot x-1/x\le-x/3`$ between $`\theta`$ and $`k\theta`$, then use $`e^t\ge1+t`$. The differential inequality follows because $`(3-x^2)\sin x-3x\cos x`$ vanishes at zero and has derivative $`x(\sin x-x\cos x)\ge0`$ there and up to $`\pi`$. For $`k\theta\ge\pi`$ we have $`k\sin\theta\ge2`$, so $`S_k\le1/(k\sin\theta)^2`$ suffices. At nonzero tilt the exact squared modulus by geometric summation is

```math
 \frac{1+c\sin^2\theta\, S_k}{1+b\sin^2\theta}.
```

Use $`S_k\le(1+v_k\sin^2\theta)^{-1}`$ and $`b=v_k+c`$. The zero tilt follows directly.

## Dispersion of the conditional means

Set $`c_1=1/2`$ and $`c_{j+1}=a_j-c_j`$, introducing new notation independent of the scalar $`c`$ above. As a function of its positive real argument $`j`$, the digit mean is increasing with derivative in $`[0,2]`$. For $`s\gt 0`$ its derivative increases and for $`s\lt 0`$ it decreases. Indeed the derivative of $`u\coth u`$ increases from 0 to 1 on the positive axis since its second derivative is $`2(u\coth u-1)/\sinh^2u`$. Hence $`0\le c_j\le a_j`$ by induction from $`a_1=1`$. Also

```math
 2c_j\le
 \begin{cases}
 a_j & s\ge0,
 \\  a_j+1 & s\lt 0.
 \end{cases}
```

To see this, $`e_j=2c_j-a_j`$ starts at zero and $`e_{j+1}=-e_j-(a_{j+1}-a_j)`$. The alternating sum of the increments, starting with the negative of the last, is nonpositive for increasing increments and bounded in absolute value by the first increment for decreasing ones.

Let $`U_j`$ indicate an uncovered vertex and write $`P_j=\Pr(U_j=1)`$. Then

```math
 A_T=\mathbb E(L\mid T)=\sum_{j=1}^n c_j(1-U_j),\qquad
 \mathop{\mathrm{Var}} A_T\le2\sum_{j=1}^n c_j^2 P_j.
```

In fact $`U_j,U_l`$ have nonpositive covariance for distinct vertices of the same color in the bipartition. Take two ordered matchings, the first missing both vertices. On the alternating path from $`j`$ in their symmetric difference, exchange the two colors of edges. Do nothing if $`j`$ is isolated. This makes the second matching miss $`j`$ and leaves the first missing $`l`$. Indeed, to reach $`l`$ the path would have to start and end with an edge of the second matching, forcing odd length. This is a weight-preserving injection by switching the same component back. It proves $`\mathbb E U_jU_l\le P_jP_l`$. Bound the two color variances separately and use $`(x+y)^2\le2x^2+2y^2`$ after centering. This argument concerns the unconditional matching law.

## Counting uncovered vertices

Expose a matching recursively from the right. Upon reaching vertex $`j`$, the probability of leaving it uncovered is $`q_j=1/R_j`$ with $`R_j=F_j(z)/F_{j-1}(z)`$. Put $`w_0=0`$ and abbreviate $`w_j=w_j(z)`$. We have

```math
 \sqrt{1+w_{j-1}}\le R_j\le 1+\sqrt{w_j}.
```

For the induction start with $`R_1=1`$. Use $`R_{j+1}=1+w_j/R_j`$. The lower bound follows from $`1+x^2/(1+x)\ge\sqrt{1+x^2}`$ for $`x=\sqrt{w_j}`$. The upper follows from $`w_j^2-w_{j-1}w_{j+1}=z^{2j}\le w_{j+1}/2`$ by using the last two terms of $`w_{j+1}`$. If $`r_j`$ is the probability of reaching $`j`$, then $`P_j=q_jr_j`$ and $`\sum_jr_j=(n+\sum_jP_j)/2`$, since each step removes one or two vertices.

Finally $`M=|T|`$ is distributed as a sum of $`\lfloor n/2\rfloor`$ independent Bernoulli variables. For the symmetric tridiagonal matrix with zero diagonal and off-diagonal entries $`\sqrt{w_j}`$, the determinant of the identity minus $`x`$ times this matrix is $`\sum_T(-x^2)^{|T|}\prod_{j\in T}w_j`$ by the last-row recurrence. The nonzero eigenvalues come in opposite pairs by the bipartition. Hence the probability generating polynomial of $`M`$ factors into $`(1+\lambda^2 t)/(1+\lambda^2)`$ over the positive eigenvalues $`\lambda`$, counted with multiplicity. The degree gives the number of factors. In particular $`(n-2M-(n\bmod2))/2`$ is also a Bernoulli sum.
