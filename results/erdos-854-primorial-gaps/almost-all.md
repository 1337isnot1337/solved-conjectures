# Almost every even difference survives

Fix $`0<\rho<1/2`$. Implied constants may depend on $`\rho`$.

Use $`L=\log N`$, $`\ell=\log L`$, and $`z=\sqrt N/L^{1/2+\rho}`$. Choose one forbidden class $`c_p`$ modulo each prime $`p<z`$ and let $`S`$ be the integers in $`[1,N]`$ avoiding all these classes.

**Difference theorem.** If $`T\subseteq S`$ and $`|S\setminus T|\le C N/L^2`$ with $`C`$ fixed, then

```math
\#\{1\le d\le N: 2\mid d,\ d\notin T-T\}=o_C(N).
```

This is uniform in the choice of classes and the deletions. The argument uses the [divisor estimates (1)–(5)](rosser.md) and the [Fourier estimate (6)](fourier.md). The minorant is signed. We convolve it with a set of actual survivors at the other endpoint.

## Choosing the first endpoint

Fix $`0<\epsilon<1/4`$. We restrict attention to $`\epsilon N\le d\le(1-\epsilon)N`$. Put

```math
w_0=\ell/10,\qquad W=\prod_{p\le w_0}p\le L^{1/5}
```

for large $`N`$, by the prime number theorem. There are $`\varphi(W)`$ allowed classes $`a\bmod W`$, those with $`a\not\equiv c_p\bmod p`$ for each $`p\mid W`$.

Each allowed class contains at least $`c_\epsilon N\ell/(W L^2)`$ members of $`S\cap[1,\epsilon N/4]`$. Indeed writing the position as $`a+Wt`$ gives an interval of $`X\sim\epsilon N/(4W)`$ consecutive integers $`t`$. The remaining primes impose one forbidden class apiece. Add arbitrary forbidden classes for the primes dividing $`W`$ to get a lower bound. We can even sieve to $`Z=\sqrt X\log X/4>z`$ for large $`N`$, adding arbitrary classes as needed. Use [OpenAI, Theorem 1.2 and (1.4)](https://github.com/openai/math/blob/main/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf) on a subinterval of length $`\lfloor Z^2/(\log Z)^2\rfloor\sim X/4`$ as in the [counting argument](transfer.md).

After deletions all but $`O_{\epsilon,C}(W/\ell)=o(\varphi(W))`$ allowed classes retain at least half this bound, by Mertens' theorem. In each of these good classes take exactly $`\lfloor c_\epsilon N\ell/(2W L^2)\rfloor`$ of the remaining positions, and take none in the others. Their union $`B`$ has size $`n\gg_{\epsilon,C}N/L^2`$. A uniform draw from $`B`$ reduces to the uniform measure on the good classes mod $`W`$. Thus the mass of each class is at most $`2/\varphi(W)`$, and the total variation distance from the uniform measure on all allowed classes tends to zero.

## The correlation

Take a smooth cutoff $`0\le\psi\le 1`$ supported in $`(0,1)`$ and identically 1 on $`[\epsilon/2,1-\epsilon/2]`$. With $`w`$ as in (6), put

```math
g(d)=\frac1n\sum_{b\in B}w(b+d)
=\int_{\mathbb R/\mathbb Z}\widehat w(\alpha)
\frac{\overline{\widehat{\mathbf 1_B}(\alpha)}}n e(-\alpha d)\,d\alpha.
```

The function $`w`$ is at most $`\mathbf1_S`$ everywhere, including outside $`[1,N]`$. At a missing difference every $`b+d`$ is outside $`T`$. Hence

```math
\sum_{d\notin T-T}\max(0,g(d))\le |S\setminus T|=o_C(N\eta),
```

by (1). It suffices to show $`g(d)\ge c\eta`$ except on $`o_{\epsilon,C}(N)`$ even integers in our range, with $`c>0`$ fixed.

Replace $`\widehat w`$ by the main term of (6) on each arc and by zero elsewhere. Parseval bounds the sum of squared errors in $`g(d)`$ over all integer $`d`$ by

```math
O_\epsilon\left(\frac{N^2}{L^{6+\rho}n}\right)
\ll_{\epsilon,C} N/L^{4+\rho}=o(N\eta^2).
```

First consider the arcs with denominator dividing $`P(y)=\prod_{p\le y}p`$ for some fixed $`y\ge2`$. For large $`N`$ these all occur among $`q\le Q=L^{200}`$. Extend the integral in $`\beta=\alpha-a/q`$ to the real line in the expression for each such arc. The total error is $`o_y(\eta)`$ uniformly in $`d`$, by (5) and the rapid decay of $`\widehat\psi`$. Fourier inversion gives $`\psi((b+d)/N)=1`$ in our range. Thus the contribution up to this error is

```math
\sum_{q\mid P(y)} K(q)\sum_{a\bmod q}^{*}e(a(c_q-d)/q)
\frac1n\sum_{b\in B}e(-ab/q),
```

where the star means reduced residues. Uniformly for these fixed denominators,

```math
\frac1n\sum_{b\in B}e(-ab/q)=e(-ac_q/q)\frac{\mu(q)}{\varphi(q)}+o_y(1).
```

Indeed the uniform measure on allowed classes reduces to the translate by $`c_q`$ of the uniform measure on the units, and the total variation error is small. Also $`K(q)/\eta=\mu(q)/\varphi(q)+o_y(1)`$ by (1) and (5). By multiplicativity of the Ramanujan sum the expression is therefore

```math
\eta\left(\prod_{p\le y}\left(1+\frac{p\mathbf1_{p\mid d}-1}{(p-1)^2}\right)+o_y(1)\right).
```

For even $`d`$ the product is at least $`2\prod_{p>2}(1-1/(p-1)^2)>0`$, independently of $`y`$.

## The remaining arcs

Write $`\mathcal Q_y`$ for the squarefree $`q\le Q`$ with $`q\nmid P(y)`$. By disjointness and Parseval the sum of squares of the remaining contribution is at most

```math
N\int_{\mathbb R}|\widehat\psi(t)|^2
\sum_{q\in\mathcal Q_y}|K(q)|^2
\sum_{a\bmod q}^{*}
\left|\frac{\widehat{\mathbf1_B}(a/q+t/N)}n\right|^2\,dt.
```

Here it is the nonnegative integral of the square that is extended. Enlarge the inner sum to all residues. Orthogonality and the triangle inequality bound it by $`q\,\mathbb P(q\mid b-b')`$ for independent uniform $`b,b'\in B`$. By (1) and (5), it suffices to prove that

```math
\lim_{y\to\infty}\limsup_{N\to\infty}
\mathbb E\sum_{\substack{q\in\mathcal Q_y\\q\mid b-b'}}
\frac{q}{\varphi(q)^2}
\left(1+\frac{(1+\log q)^{18}}{\ell^2}\right)=0. \tag{8}
```

Indeed this makes the squared norm divided by $`N\eta^2`$ arbitrarily small. Chebyshev's inequality with the uniform positive lower bound for the finite product then proves the desired assertion for $`g`$.

The diagonal $`b=b'`$ costs at most $`O(Q^2(1+\log Q)^{18}/n)=o(1)`$ in (8). Write $`r=b-b'`$, $`a_p=p/(p-1)^2`$ and $`\theta=1/\log w_0`$. For $`0\le u\le\theta`$ form the products

```math
A_u=\prod_{\substack{p\le w_0\\p\mid r}}(1+a_p p^u),
\qquad
H_u=\prod_{\substack{w_0\lt p\le Q\\p\mid r}}(1+a_p p^u).
```

The second moment of $`A_u`$ is bounded uniformly. Indeed under two independent uniform allowed classes the events $`p\mid r`$, $`p\mid W`$, are independent with probabilities $`1/(p-1)`$. The second moment there is a product of factors $`1+O(1/p^2)`$ since $`p^u\le e`$. Our actual measure on pairs modulo $`W`$ is bounded by four times that measure. The same argument shows that $`A_0`$ minus its subproduct through $`y`$ has second moment tending to zero as $`y\to\infty`$, uniformly for $`w_0\ge y`$. Use $`(A-B)^2\le A^2-B^2`$ for $`0\le B\le A`$ under the uniform measure.

On $`r\ne0`$ we have $`\mathbb E[\mathbf1_{r\ne0}(H_\theta-1)^2]=o(1)`$. To see this choose $`m=\lfloor c w_0\log w_0\rfloor`$ with sufficiently small absolute $`c>0`$. Averaging instead over integers $`1\le r\le N`$ and expanding gives

```math
\frac1N\sum_{r=1}^N H_\theta(r)^m
\le \prod_{w_0\lt p\le Q}\left(1+\frac{(1+a_p p^\theta)^m-1}{p}\right)
\le\exp(o(m)).
```

For the last bound use $`m a_p p^\theta\le \tfrac14\log w_0`$, since $`p^{-1+\theta}`$ is decreasing, and bound the logarithm by $`O(mw_0^{1/4}\sum_{p>w_0}p^{-2+\theta})=o(m)`$. Each nonzero value of $`|b-b'|`$ has probability at most $`2/n`$. Hölder's inequality bounds the second moment on the off-diagonal by $`(2N/n)^{2/m}\exp(o(1))=1+o(1)`$, because $`\log(N/n)=O(\ell)=o(m)`$. The claimed convergence follows since $`H_\theta\ge1`$ and the diagonal has probability $`1/n`$.

Expanding the products, the part of (8) without the logarithmic weight, off the diagonal, is bounded by the expectation of $`A_0(H_0-1)`$ plus the expectation of $`A_0`$ minus its subproduct through $`y`$, restricted to $`r\ne0`$. This tends to zero in the indicated order by Cauchy–Schwarz. The remaining part is bounded by

```math
\ll \frac{(\log w_0)^{18}}{\ell^2}
\mathbb E[\mathbf1_{r\ne0}A_\theta H_\theta]=o(1)
```

by $`(1+\log q)^{18}\ll(\log w_0)^{18}q^\theta`$ and the same moment bounds. This proves (8), and so proves the difference theorem in our restricted range. Letting $`\epsilon\to0`$ completes the proof.
