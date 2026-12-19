# Binary growth from the order or a moving rational return

Fix $`C>0`$, set $`n=\lceil C\log p\rceil`$, and take independent fair bits $`\xi_i`$. For $`x\in\mathbb F_p^\times`$ of order $`q`$, let $`S_n(x)`$ be the set of possible sums $`\sum_{i=0}^{n-1}\xi_i x^i`$ and $`E=-\log\max_z\Pr(\sum_{i=0}^{n-1}\xi_i x^i=z)`$. At every sufficiently large prime, uniformly in the order,

```math
 \log|S_n(x)|\ge E\gg_C\min\{q,n^2/q\}.                               \tag{1}
```

In particular the support grows exponentially in $`n`$ when $`q\asymp n`$. Throughout $`n/f(n)\le q\le nf(n)`$ the exponent is at least $`c_Cn/f(n)`$. For $`1\le f(n)=o((\log n/\log\log n)^3)`$ this exceeds the usual Dobrowolski scale by a factor tending to infinity. The original large-order cutoff $`q\ge(\log_2p)^2`$ lies beyond this interval. A short power hit gives a separate bound there. [General bound at logarithmic width](three-fixed-block-constructions-for-every-prime-cycle.md#an-unconditional-product-at-logarithmic-width)

Suppose $`x^a=u/v\bmod p`$ for $`a\ge1`$ and coprime nonzero integers $`u,v`$, where $`p\nmid uv`$ and $`u/v\ne\pm1`$. Write $`W=|u|+|v|`$. At **every** order, uniformly in these parameters,

```math
 E\gg_C n\min\left\{1,\frac n a,
       \frac{\log(2+\log W)}{\log(2W)}\right\}.                       \tag{2}
```

One may use the least return exponent for a specified target, or the best bound over different targets. In particular $`a\le nf`$ and $`\log W\le f\log(2f)`$ give $`E\gg_C n/f`$ for $`f\ge1`$. Equation (2) also holds with $`a=\deg G`$, $`W=\lVert G\rVert_1\ge2`$ for a nonconstant integer polynomial $`G`$ vanishing at $`x`$ with no algebraic unit among its roots. For example, if an integral polynomial $`F`$ represents one half, take $`G=2F-1`$. A monic unit factor would have positive degree and nonzero leading and constant coefficients modulo two, so could not divide the constant $`1`$ there. If $`\deg F=O(n)`$ and $`\lVert F\rVert_1\le n^{O(1)}`$, we obtain $`E\gg n\log\log n/\log n`$, with constants depending on $`C`$ and the given degree and cost bounds. The earlier elementary estimate gives $`\log|S_n(x)|\gg n/\log n`$ in this case. [One short modular relation](ordinary-binary-growth-from-one-short-modular-relation.md)

## Lifting with the observed atom

Put $`L=\log p`$ and $`\delta=E/L`$. If $`\delta`$ exceeds a sufficiently small constant depending only on $`C`$, then $`E\gg_C n`$ already. Otherwise put $`w=(\log 2)/(8\delta)`$ and $`b=\lfloor L/w\rfloor`$. For $`p\ge p_0(C)`$ and $`0<\delta\le\delta_0(C)`$ we have $`b+1<n`$ and $`n/L\le C+1`$. We construct a native algebraic unit at the observed $`\delta`$, which can tend to zero with $`p`$.

Identify length-$`t`$ integer vectors with polynomials of degree below $`t`$. Their evaluation kernel $`L_t`$ at $`x`$ has covolume $`p`$. Among primitive sublattices $`M\subseteq L_t`$ minimize $`\log\det M-w\,\mathrm{rank}(M)`$, choosing a minimizer of largest rank, and write $`V_t=\mathrm{span}_{\mathbb Q} M`$, $`k_t=t-\dim V_t`$. Such a minimum exists since the squared covolumes are positive integers. Every rank-$`j`$ quotient of $`M`$ by a primitive kernel, with its orthogonal quotient metric, has determinant at most $`e^{wj}`$ by comparison with the kernel. In the projection $`\Gamma_t`$ of $`L_t`$ off $`V_t`$, every nonzero rank-$`j`$ sublattice has determinant strictly greater than $`e^{wj}`$ by comparison with its saturated inverse image. Since $`\det M\ge1`$ and $`\det M\det\Gamma_t=p`$, we have $`k_t\le b`$.

The two length-increasing isometries $`F\mapsto F,TF`$ carry $`V_t`$ into $`V_{t+1}`$. Otherwise composing with projection off $`V_{t+1}`$ would give an image of positive rank $`j`$ and determinant greater than $`e^{wj}`$ by the projection bound, but at most $`e^{wj}`$ by contraction from the quotient by its kernel. For $`V_t\ne0`$, the space $`V_t+TV_t`$ has dimension at least $`1+\dim V_t`$, by its top degree. Thus $`k_t`$ cannot increase for $`t\ge n`$.

If $`k_t=0`$ at $`n\le t\le n+b+1`$, every sublattice of the dual of $`e^{-w}L_t`$ has determinant at least one by the quotient bound. The Euclidean covering theorem yields a representative of each integral coset of norm at most $`Ae^w\sqrt t`$ and hence one-norm at most $`R=Ae^w t`$, with $`A`$ absolute. Translating any fiber in the uniform $`Q`$-digit cube by these $`p`$ representatives gives disjoint sets. Their unit cells lie in a cube of side $`Q`$ enlarged by the one-norm ball of radius $`R`$. Its volume divided by $`Q^t`$ is $`\sum_{i=0}^t\binom ti(2R/Q)^i/i!\le\exp(2\sqrt{2tR/Q})`$, by integrating the outer coordinate simplices. Thus the largest $`Q`$-digit atom is at most $`p^{-1}\exp(2t\sqrt{2Ae^w/Q})`$. Take the least power of two $`Q=2^j\ge A_Ce^w`$ so the bound is at most $`p^{-3/4}`$, using $`t/L\le2(C+1)`$. Decreasing $`\delta_0(C)`$ gives $`j\le2w/\log2`$. Splitting into $`j`$ independent binary digit planes would give $`E_t\ge3\delta L`$, while splitting the $`t\le2n`$ sites into two shorter words gives $`E_t\le2E`$, where $`E_t`$ is the corresponding width-$`t`$ exponent. [Letwin, Reis and Rothvoss, Theorem 1.2](https://arxiv.org/pdf/2610.29238#page=4)

Consequently two consecutive positive codimensions agree at some $`n\le t\le n+b`$. There $`V=V_t`$ satisfies $`\dim(V+TV)=1+\dim V`$. In this equality case $`V=D\mathbb Q[T]_{<\dim V}`$ for a primitive integral polynomial $`D`$: for dimension one take its generator, and otherwise $`U=\{f\in V:Tf\in V\}`$ has codimension one and $`U+TU=V`$ by the same dimension bound, giving induction. Thus $`\deg D\le k_t`$. Every integer point in $`V`$ vanishes at $`x`$, since otherwise its evaluation kernel $`M`$ would have index $`p`$ in the integer points of $`V`$, giving $`\det M\ge p`$ in contradiction to $`\det\Gamma_t>1`$. In particular $`D(x)=0`$.

On padding the $`n`$ original bits with zeros, the projected points of each modular fiber lie in one translate of $`\Gamma_t`$ and in a ball of radius $`\sqrt n/2`$. The Gaussian sum on a translate is at most its centered value by Poisson summation. Applying the Gaussian-mass theorem to $`e^{-w}\Gamma_t`$ therefore bounds the number of these points by

```math
 \exp(\pi n/(4s^2))
 \left(1-\exp[-e^{2w}/(2\mathrm e s^2)]\right)^{-k_t}
 \le \exp(nK(1+w)e^{-2w}),
 \qquad s^2=\frac{e^{2w}}{4\mathrm e(1+w)},
```

where $`K`$ is absolute. Choose $`\delta_0(C)`$ so the exponent is at most $`E`$ and $`2E<n\log2`$. The largest fiber then has two distinct words with equal projection. Their signed difference is divisible by $`D`$ and has leading and lowest nonzero coefficients $`\pm1`$. Hence a marked nonmonomial irreducible factor $`P`$ of $`D`$ is a monic integral unit polynomial. Write $`\alpha`$ for a complex root, $`d=\deg P`$, $`H=\log M(P)`$ and $`E_\alpha`$ for the native width-$`n`$ exponent. Equal projections imply equal evaluations at $`\alpha`$, so $`d\le b`$ and $`E_\alpha\le2E`$, including when $`P`$ is cyclotomic. [Letwin, Reis and Rothvoss, Corollary 4.4](https://arxiv.org/pdf/2610.29238#page=19)

The native maximum-atom inequality gives $`I(H)\le E_\alpha/n`$, where $`I`$ is increasing and $`I(h)/h\to1`$ at zero. For the degree, split the native word into $`k=\lfloor n/d\rfloor`$ consecutive power bases and discard leftover factors in the Fourier upper bound. In each integral basis the character coordinates are independent uniform circle coordinates. Hölder gives $`e^{-E_\alpha}\le(\int_0^1|\cos(\pi u)|^k\,du)^d\le(A'/\sqrt k)^d`$ for an absolute $`A'`$. Since $`d\le8E/\log 2`$, we have $`k\gg n/E`$, which is uniformly large on decreasing $`\delta_0(C)`$. Hence

```math
 H\ll_C E/n,\qquad d\ll_C E/\log(2+n/E).                               \tag{3}
```

These characteristic-zero estimates have no prime threshold. [Native atom inequality](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber)

## Separating a power return

For any $`G\in\mathbb Z[T]`$ with $`G(x)=0\bmod p`$ and $`G(\alpha)\ne0`$, multiplication by $`G(\alpha)`$ on $`\mathbb Z[\alpha]`$ has determinant divisible by $`p`$. Its image reduces to zero under evaluation at $`x`$, a nonzero linear functional in characteristic $`p`$. Taking the product over the embeddings gives

```math
 L\le d\log\lVert G\rVert_1+(\deg G)H.                               \tag{4}
```

This applies to $`G=vT^a-u`$, since a rational algebraic unit is $`\pm1`$. More generally it applies to every $`G`$ in (2). Write $`z=E/n`$ and $`U=\deg G`$. By (3) and (4), either $`zU/n\gg_C1`$ or $`z\log W/\log(2+1/z)\gg_C1`$. The latter implies $`z\gg_C\log(2+\log W)/\log(2W)`$ since $`z/\log(2+1/z)`$ increases, and at $`z=\log(2+y)/(1+y)`$ it is $`\asymp1/(1+y)`$ for $`y\ge0`$. This proves (2).

For (1), if $`\alpha`$ is nontorsion use $`G=T^q-1`$ in (4), giving $`E\gg_C n\min(1,n/q)`$. If $`\alpha`$ has order $`r`$, then $`q\mid r`$. The finite native cyclotomic prefix estimate gives absolute constants $`c>0`$ and $`A_0`$ such that $`\ell`$ fair bits at a primitive $`r`$-th root have largest atom at most $`e^{-c\ell}`$ whenever $`r\ge A_0\ell`$ and $`\ell`$ is sufficiently large. Use $`\ell=\lfloor\min(q,n)/A_0\rfloor`$ and condition on the other digits. This gives $`E_\alpha\gg\min(q,n)`$, including bounded values of $`\min(q,n)`$ by retaining the first bit. Since $`E_\alpha\le2E`$, taking the weaker of the two cases proves (1). [Uniform finite prefix estimate](near-full-binary-entropy-for-prefixes-of-high-order-roots-of-unity.md)

## A gain at orders with many small prime factors

Suppose $`q=nf`$, where $`f\to\infty`$, and every prime up to $`(\log f)/3`$ divides $`q`$. Then

```math
 E\gg_C n\frac{\log\log f}{f}.                                      \tag{5}
```

The cyclotomic case just gave $`E\gg_C n`$ here. Otherwise choose any $`s\mid q`$ and use $`G=\Phi_s(T^{q/s})`$ in (4), since $`x^{q/s}`$ has exact order $`s`$. Each root of the cyclotomic polynomial $`\Phi_s`$ has modulus one, so $`\lVert\Phi_s\rVert_1\le2^{\varphi(s)}`$. Equations (3) and (4) give the more general bound

```math
 E\gg_C n\min\left\{1,\,
 \frac{n s}{q\varphi(s)},\,
 \frac{\log(2+\log\lVert\Phi_s\rVert_1)}{\log(2\lVert\Phi_s\rVert_1)}\right\}
 \qquad(q\ge n,\ s\mid q).                                           \tag{6}
```

Take $`s`$ to be the product of the primes up to $`(\log f)/3`$. The prime number theorem gives $`s\le\sqrt f`$ for large $`f`$, while Mertens' product gives $`\varphi(s)/s\ll1/\log\log f`$. The last term of (6) is $`\gg1/\sqrt f`$ and (5) follows. For example, if $`f\asymp(\log n/\log\log n)^3`$, this gains an unbounded factor $`\gg\log\log f`$ over the general exponent.
