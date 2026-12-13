# Low inversion counts

Let $`n\ge4096`$, $`2\le i\le\binom n2-2`$. We prove the strict step-two inequality at $`i`$ if $`i\le60`$ or if the tilt with $`\mathbb E L=i`$ has $`s\le-1/80`$. This is the one range in which we do **not** project to one parity before bounding the Fourier integral. Very low digits can be almost deterministic, so here the randomness of the matching itself supplies part of the smoothing.

## The first 60 places

Put $`B_j=\binom{n-j}j`$. There are $`B_j`$ matchings of size $`j`$ by closing up the mandatory spaces between edge starts. Assigning digit one throughout gives $`a_{n,j}\ge B_j`$. For $`0\le j\le62`$, a matching of size $`m=j-2r`$ contributes at most $`j^r/r!`$ assignments, by distributing $`r`$ units of excess among $`m`$ positions. This bound includes the empty matching with its single assignment at zero. For $`1\le l\le j`$,

```math
 \frac{B_{l-1}}{B_l}
 =\frac{(n-l+1)l}{(n-2l+1)(n-2l+2)}
 \le\frac{62n}{(n-124)^2}\lt .0162.
```

Hence $`a_{n,j}\le B_j\exp(62\cdot.0162^2)\lt 1.017 B_j`$. The same quotient divided by $`l`$ is increasing, since $`(n-l+1)/(n-2l+2)`$ and $`1/(n-2l+1)`$ both increase. Thus for $`2\le i\le60`$,

```math
 \frac{B_i^2}{B_{i-2}B_{i+2}}
 \ge\frac{(i+1)(i+2)}{i(i-1)}\gt 1.017^2.
```

This proves the comparison here.

## A homogeneous suffix

Assume $`i\ge61`$ and $`a=-s\ge1/80`$. Define

```math
 z=e^{-a},\quad w=\frac z{1-z^2}=\frac1{2\sinh a}\le40,\quad
 b=4w^2,\quad A=\sqrt{1+b}=\coth a.
```

An unbounded digit $`X`$ takes value $`1+2r`$ with probability $`(1-z^2)z^{2r}`$ for $`r\ge0`$. Its mean and variance are $`A,b`$. The digit at edge $`k`$ of [the path](PATH.md) is the restriction to $`r\lt k`$, and the edge weight is $`w(1-z^{2k})`$. In particular $`i\le n w A`$, since a specified edge has probability at most its weight by deleting that edge.

Set

```math
 K=\left\lceil\frac{5\log n}{2a}\right\rceil,\qquad
 \frac{K+3}{n}\le \gamma=\frac{42w+25}{4096}\lt .417.
```

Here $`1/a\le\coth a=A\le1+2w`$ and $`(\log n)/n`$ decreases. Consider a modified law. On edges starting strictly after $`K`$, allow the unbounded digit with weight $`w`$. Equivalently every labeled matching still has weight $`z^{\text{sum of digits}}`$ but we allow extra labels. Write $`\widetilde L`$ for its total. Conditioning on no excessive label exactly recovers the original law, and the event of an excessive label has probability

```math
 \delta\le (n/2)e^{-2aK}\le1/(2n^4).
```

Consequently the characteristic functions differ by at most $`2\delta`$ everywhere. Moreover

```math
 |\mathbb E\widetilde L-i|\le A/n.
```

Indeed conditional on any matching the second moment of each digit is at most $`A^2+b\le2A^2`$. Cauchy–Schwarz gives $`\mathbb E\widetilde L^2\le n^2 A^2/2`$. The deviation of a conditional mean on an event of probability $`1-\delta`$ from the mean is at most the standard deviation times $`\sqrt{\delta/(1-\delta)}`$, by the variance decomposition.

Condition now on whether edge $`K`$ is present, denoting its indicator by $`C`$. The prefix has $`K-C`$ vertices, the suffix has $`l=n-K-C`$ vertices, and edge $`K`$ with its original digit is added separately if present. The two paths and that digit are conditionally independent. The suffix is homogeneous. Put

```math
 t=\sqrt{1+4w},\quad p=\frac{1-1/t}{2},\quad r=\frac{w}{t^3},
 \qquad c=bp+(1+b)r.
```

For the number $`M`$ of suffix edges, write $`m=\mathbb EM`$, $`U=\mathop{\mathrm{Var}} M`$, at fixed $`l`$. We use

```math
 (l-2)p\le m\le(l+2)p,\qquad (l-2)r\le U\le(l+2)r. \tag{1}
```

To verify these estimates, apply $`D=w\,d/dw`$ and $`D^2`$ to the logarithm of the suffix partition function. By the two-term recurrence with constant edge weight it equals

```math
 \frac{((1+t)/2)^{l+1}}{t}\left(1-(-\rho)^{l+1}\right),
 \qquad \rho=\frac{t-1}{t+1}.
```

Without the last factor the two derivatives of the logarithm are $`(l+1)p-2w/t^2`$ and $`(l+1)r-2w/t^4`$, with subtractions at most $`2p,2r`$ respectively. Since $`D\log\rho=1/t`$, $`D^2\log\rho=-2r`$, $`\rho\le w`$, $`\rho\lt .86`$ and $`l\gt 2300`$, the two contributions of the last factor have absolute value at most $`10(l+1)^2 w(.86)^l\lt w/13^3\le\min(p,r)`$. This proves (1).

## Independent summands on the suffix

As proved by the tridiagonal determinant in [the path model](PATH.md), $`M`$ has the law of a sum of independent Bernoulli variables. Every probability $`P`$ in that sum is at most $`4w/(1+4w)`$ because all eigenvalues have absolute value at most $`2\sqrt w`$ by the row sums. The suffix digit sum therefore has the law of a sum of independent variables $`Y=BX`$, with independent Bernoulli $`B`$ of parameter $`P`$ and unbounded digit $`X`$ in each term. Indeed, conditional on the count, the original suffix digits were independent and identically distributed. Their total variance is $`b m+A^2 U`$. For a single summand we have

```math
 v=\mathop{\mathrm{Var}}Y=P(b+(1-P)A^2),\qquad
 \frac{\mathbb E|Y-\mathbb EY|^3}{v}
 \le\frac{A(1+6b)}{b+A^2/(1+4w)}\le6A .
```

In fact $`\mathbb E X^3=A(1+6b)`$ by geometric summation. For nonnegative $`Y`$, bounding the last factor in $`|Y-\mathbb EY|^3`$ by $`Y+\mathbb EY`$ gives the upper bound $`\mathbb E Y^3-(\mathbb E Y)\mathbb E Y^2`$. The final inequality follows from $`6(1+4w^2)\ge1+4w`$.

The digit characteristic function $`\phi`$ has squared modulus $`1/(1+b\sin^2\theta)`$ and real part $`\cos\theta/(1+b\sin^2\theta)`$. Thus

```math
 1-|1-P+P\phi|^2
 =\frac{v\sin^2\theta+P(1-P)(1-\cos\theta)^2}{1+b\sin^2\theta}.
```

In particular the whole suffix satisfies the second modulus bound in [the Fourier estimate](FOURIER.md) with parameter $`b`$ and its own variance. The same bound still holds, with variance updated, if we add independent original digits, by the digit bound in [the path model](PATH.md) and $`\log(1+x)\ge x/(1+x)`$. On $`[\pi/2,\pi]`$ the real part of $`\phi`$ is nonpositive, so the squared modulus of a summand is at most $`1-2P(1-P)`$. The whole suffix then has modulus at most $`e^{-U}`$.

## What to condition on

For $`w\lt 4`$ fix the entire prefix and any crossing digit in addition to $`C`$. For $`w\ge4`$ fix just the matching in the prefix in addition to $`C`$, leaving all digits random. Given this information, denote the mean and variance of $`\widetilde L`$ by $`Z,V`$. By (1),

```math
 V_-=(n-K-3)c\le V\le V_+=(n-K+2)c+\mathbf1_{\{w\ge4\}} b(K+1)/2 .
```

All individual variances are bounded by

```math
 v_{\max}=\max\left(b,(1+2b)\frac{4w}{1+4w}\right).
```

One can take $`H=6A`$ in the third moment estimate since $`\sqrt{4+9b}\le6A`$ also for the original digits.

We bound the variance of $`Z`$ in two stages. First, changing $`C`$ changes the mean given just $`C`$ by at most $`2A`$. On each of the two paths, adding a last vertex increases the mean by a number between zero and $`A`$. To see this, let $`\Delta_j`$ be the increase on going to $`j`$ vertices. Then $`\Delta_j=(1-q_j)(a_{j-1}-\Delta_{j-1})`$ by the last-vertex recurrence, where $`a_{j-1}`$ is the corresponding digit mean. These means increase and are bounded by $`A`$, so induction from $`\Delta_1=0`$ proves the assertion. In the homogeneous suffix use the constant mean $`A`$. Adding the crossing edge gains at most $`A`$ while shortening both paths loses at most $`2A`$. Thus the variance between the two choices of $`C`$ is at most $`A^2`$, and also at most $`4w A^2`$ since $`\Pr(C=1)\le w`$.

For $`w\lt 4`$ the remaining variance is bounded by

```math
 (1+2b)K\min(w,1/2)+b.
```

Indeed the original prefix has expected edge count $`m'\le K\min(w,1/2)`$. Its mean conditional variance is at most $`bm'`$. The variance of its conditional mean is at most $`A^2m'`$, as follows. If $`M_j`$ counts edges starting at or after $`j`$, then $`\mathop{\mathrm{Var}} M_j\le\mathbb E M_j\le m'`$. After marginalizing over earlier starts this is a path matching count, with first weight replaced by $`w_j F_{j-1}(z)/F_j(z)`$ according as choosing the edge excludes its left neighbor. The same Bernoulli factorization applies. Write the conditional mean as $`\sum_j(a_j-a_{j-1})M_j`$, taking $`a_0=0`$. The standard deviation is subadditive, and the sum of the nonnegative increments is at most $`A`$. This proves the bound, including an extra $`b`$ for the possible crossing digit.

For $`w\ge4`$ the remaining variance comes only from movement of the prefix mean. By [the uncovered-vertex estimate](PATH.md), it is at most $`(A+1)^2\mathbb E f'/2`$ at fixed $`C`$, where $`f'`$ is the number uncovered in the prefix. The [averaging estimate](MIDDLE.md) gives

```math
 \mathbb E f'/n\le F=\tfrac12(\sqrt{\gamma T}+T),\qquad
 T=\gamma/w+.0023.
```

Indeed on this prefix the sum of the bounds $`g_j^2=1/j+1/w`$ is at most $`1+\log n+K/w\le nT`$ and the sum of the $`g_j`$ is at most $`\sqrt{KnT}`$.

## Numerical margins

Put

```math
 D_0=\sqrt{\mathbb E (Z-i)^2/V_-},\qquad
 H_0=H/\sqrt{V_-},\qquad G=V_+/V_- .
```

The following uniform bounds suffice. In the first range use the smaller third moment constant specified below.

```math
 V_-\ge32,\qquad v_{\max}\le.003 V_-,\qquad
 G^{3/2}(2.26D_0^2+4D_0 H_0+2.30H_0^2)\lt 1.10. \tag{2}
```

**Small weights.** If $`w\le1/20`$ then $`nw\ge61/A\gt 60`$. We have $`\gamma\lt .007`$, $`V_-\ge(n-K-3)r\gt .75nw`$ and $`v_{\max}\le4.08w`$. One may take $`H=1.30`$ from the sharper third moment bound for $`Y`$ since $`b\le.01`$ and only suffix digits are random given the conditioning. In the preceding prefix variance estimate use the bound $`4wA^2`$ for the variance between choices. We obtain

```math
 D_0\le
 \sqrt{\frac{(1+2b)Kw+b+4w A^2}{V_-}}+\frac{A}{n\sqrt{V_-}}
 \lt .11,\qquad H_0\lt .20,\qquad G\lt 1.002,
```

which proves (2).

**Remaining weights.** For $`1/20\le w\le40`$ define $`v_0=(1-\gamma)c`$. Then $`V_-\ge n v_0`$. Use

```math
 (Q,J)=
 \begin{cases}
 \left((1+2b)\gamma\min(w,1/2)+(b+A^2)/4096,0\right)& w\lt 4,
 \\ \left((A+1)^2 F/2+A^2/4096,\gamma b/(2c)\right)& w\ge4 .
 \end{cases}
```

By the preceding estimates $`\mathop{\mathrm{Var}} Z\le nQ`$. We have $`A^2\lt 4096v_0`$ here. Using the mean change at most $`A/n`$ under the modification gives

```math
 D_0\le\sqrt{Q/v_0}+.001,\qquad
 H_0\le 6A/\sqrt{4096v_0},\qquad
 G\le1+\frac{5/4096+J}{1-\gamma}.
```

For reproducibility, the function `check_left` in [the rational checker](check_inversion_bounds.py) verifies $`A^2\lt 4096 v_0`$ and (2) with these bounds. It splits $`[1/20,4]`$ in steps of $`1/200`$ and $`[4,40]`$ in steps of $`1/20`$. On each interval $`[l,h]`$ it uses a lower bound on $`c`$ by replacing $`w`$ with $`l`$ in increasing factors and with $`h`$ in decreasing factors,

```math
 c\ge2l^2(1-1/\sqrt{1+4l})+(1+4l^2)l/(1+4h)^{3/2}.
```

It uses upper endpoints in $`b,A,\gamma`$ and in both increasing entries of $`v_{\max}`$, and bounds $`T`$ above by $`\gamma(h)/l+.0023`$. Roots are bounded outward by integer square roots on a grid of spacing $`10^{-16}`$. It compares the square of the last expression in (2) with $`1.10^2`$ after substituting the upper bounds. The subdivision includes both choices at their common endpoint.

## The integral

Given the chosen conditioning, the first row of [the Fourier estimate](FOURIER.md) applies with the second modulus bound since $`b\le6400`$. Averaging it and using Cauchy–Schwarz on $`|Z-i|`$, we get

```math
 V_+^{3/2} I(\widetilde L,i)
 \ge1.15-G^{3/2}(2.26D_0^2+4D_0H_0+2.30H_0^2)\gt .05 .
```

Here $`I`$ integrates only up to $`\pi/2`$. To extend to $`\pi`$, the cost in absolute value before scaling is at most $`(\pi/4)\exp(-(n-K-3)r)`$ by (1) and the suffix bound. For $`w\ge1/20`$ we have $`(n-K-3)r\gt .011n`$, since $`r=w/(1+4w)^{3/2}`$ takes its minimum on this interval at one of the endpoints. For $`w\le1/20`$ the exponent magnitude exceeds $`.75nw\gt 45`$ and $`V_+\le2nw`$. In general $`V_+\le6500n`$ from the formula for $`c`$ and $`b\le6400`$. Thus even after scaling, the cost is below $`.001`$ in either case. Finally replacing $`\widetilde L`$ by $`L`$ costs at most

```math
 \pi\delta V_+^{3/2}\le\frac{\pi(6500n)^{3/2}}{2n^4}\lt .001 .
```

The full integral is positive. [Fourier inversion](PATH.md) now proves the strict comparison at $`i`$.
