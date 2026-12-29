# One integral projection of growing rank for compact Salem interlacers

Let $`\beta\le5/4`$ be Salem of degree $`2d`$, $`h=\ln\beta`$, and $`t_i=2\cos\theta_i`$ its compact trace nodes, $`1\le i\lt d`$. Put $`t_d=\beta+\beta^{-1}`$, $`\varepsilon=t_d-2`$, $`N=2d-2`$, and let $`p`$ be the monic trace polynomial. The compact interlacing simplex $`\Delta`$ has vertices $`V_i(X)=p(X)/[(X-t_d)(X-t_i)]`$. By Lagrange interpolation on the compact nodes its interior consists of the monic degree-$`(d-2)`$ polynomials strictly interlacing those nodes.

For every positive integer $`m\le d-2`$ satisfying
```math
 2m\le N/2,\qquad 50000m^3\ln(2N)\le N,\qquad \varepsilon m(m+1)\le1/16, \tag{1}
```
there is one interior point $`K_*`$ whose first $`m`$ coefficients below the leading one are all integers. Each vertex occurs with weight at least $`3/[4(d-1)]`$. Write $`\kappa_*=2y_0`$, where $`y_0>0`$ solves $`y_0\tanh y_0=1`$. Given $`0<\kappa<\kappa_*`$ and any sequence of Salem bases with $`h\to0`$, the same integral coefficient vector specified below is realized eventually for every $`m`$ with $`(m+1)h\le\kappa`$, with vertex weights at least $`c_\kappa/(d-1)`$. If $`\liminf(m+1)h>\kappa_*`$ along such a sequence, even a probability measure on the full circle cannot realize these moments. The construction controls these first $`m`$ coefficients. This does not establish integrality of the remaining coefficients or produce a full integral interlacer or a Salem gap. The cutoff concerns the specified vector. Multiplication by $`k`$ gives the corresponding statement at each integral leading coefficient $`k\ge1`$.

## The coefficient lattice

Use $`C_j(z+z^{-1})=z^j+z^{-j}`$ for $`j\ge1`$, with $`C_0=2`$. Define $`\Lambda(1)=0`$, $`\Lambda(C_j)=j`$. This additive functional is integral because $`1,C_1,C_2,\ldots`$ form a monic integral basis. Seek positive weights summing to one at the compact nodes with
```math
 \sum_{i\lt d} w_i\frac{A(t_d)-A(t_i)}{t_d-t_i}=\Lambda(A)\quad(\deg A\le m+1). \tag{2}
```
The left-hand functional $`L`$ satisfies $`L(1)=0`$ and $`L(TA)=t_dL(A)+\sum_iw_iA(t_i)`$. The recurrence $`TC_j=C_{j+1}+C_{j-1}`$ implies $`\Lambda(T)=1`$ and $`\Lambda(TC_j)-t_d\Lambda(C_j)=-\varepsilon j`$ for $`j\ge1`$. Induction on degree makes (2) equivalent to
```math
 \sum_{i\lt d} w_i\cos(j\theta_i)=-\varepsilon j/2,\qquad 1\le j\le m. \tag{3}
```
For $`p(X)=\sum_s p_s X^s`$ let $`B_a(Y)=\sum_{s>a}p_sY^{s-a-1}`$, the coefficient of $`X^a`$ in $`(p(X)-p(Y))/(X-Y)`$. Its secant at $`t_i,t_d`$ is exactly the coefficient of $`X^a`$ in $`V_i`$. Thus on $`K_*=\sum w_iV_i`$ the $`m`$ coefficients indexed by $`a=d-3,\ldots,d-m-2`$ take the explicit integers $`\Lambda(B_a)`$. Conversely these $`B_a`$ together with $`1,T`$ give a triangular integral basis through degree $`m+1`$, so those coefficients determine (2). Positive weights give an interior integral point in the full-dimensional coefficient projection.

## The actual compact nodes

Write $`z_1,\ldots,z_N`$ for the compact conjugates including each inverse pair, and $`s_j=N^{-1}\sum_i z_i^j`$, the real average of $`\cos(j\theta_i)`$ on the $`d-1`$ nodes. Put $`s_0=1`$. Here $`N\ge4`$ since a positive $`m`$ requires $`d\ge3`$. The Salem discriminant is a nonzero integer. The two real roots have distance $`\beta-\beta^{-1}<1`$, and their distances from any unit-circle point have product at most $`(1+\beta)(1+\beta^{-1})\le9/2`$. Thus $`\sum_{i\ne l}\ln|z_i-z_l|\ge-2N\ln(9/2)`$. Taking $`q=1-1/N`$ in $`|1-e^{iu}|\le q^{-1/2}|1-qe^{iu}|`$ and expanding the logarithmic circle kernel gives
```math
 \sum_{j\ge1}\frac{q^j}{j}\left|\sum_i z_i^j\right|^2
 \le N\ln N+2N\ln(9/2)-\tfrac12N(N-1)\ln q\le3N\ln(2N).
```
Here the diagonal contributes $`N\ln(1-q)`$ before removal, and $`-(N-1)\ln q\le1`$. Since $`q^{-j}\le2`$ for $`j\le N/2`$, $`|s_j|\le\sqrt{6j\ln(2N)/N}`$ for $`1\le j\le N/2`$.

On the nodes with uniform probability let $`c_j=\cos(j\theta)`$, $`g_j=c_j-s_j`$. Their centered Gram matrix through $`m`$ has entries $`G_{jl}=(s_{j+l}+s_{|j-l|})/2-s_js_l`$. If $`|s_j|\le s`$ for $`1\le j\le2m`$ and $`ms\le1/64`$, then $`\|G-I/2\|_{1\to1}\le2ms`$ and $`\|G^{-1}\|_{1\to1}<4`$. Under (1) take $`s=\sqrt{12m\ln(2N)/N}`$. The targets $`v_j=-\varepsilon j/2-s_j`$ satisfy $`\|v\|_1\le ms+\varepsilon m(m+1)/4\le1/32`$. The density $`1+\sum b_j g_j`$, $`b=G^{-1}v`$, has uniform mean one, the specified moments (3), and value at least $`1-2\|b\|_1\ge3/4`$ everywhere. Divide by $`d-1`$ to obtain the weights.

## Exact cutoff on the circle

Set $`n=m+1`$. The symmetric Toeplitz matrix of the desired circle moments $`c'_0=1`$, $`c'_j=-\varepsilon |j|/2`$ for $`0<|j|\le m`$ is $`T_n=I-(\cosh h-1)D_n`$, $`(D_n)_{il}=|i-l|`$ for $`0\le i,l\lt n`$. Positive semidefiniteness is necessary and sufficient. For sufficiency represent the matrix by Gram vectors. Equality of the two shifted Gram matrices gives the isometry sending the first $`m`$ vectors to the last $`m`$ vectors, which extends to a unitary on their joint ambient space. Its spectral measure at the first vector has the desired moments. Reflection symmetrization gives an even measure.

The path-distance Perron eigenvalue used here was computed by Ruzieh and Powers. The following short calculation fixes the normalization of our Toeplitz moments. [Ruzieh and Powers, The distance spectrum of the path](https://doi.org/10.1080/03081089008818032).

We have $`T_n\ge0`$ exactly when
```math
 n\tanh(h/2)\tanh(nh/2)\le1. \tag{4}
```
Take $`v_i=\cosh((i-(n-1)/2)h)>0`$. The second difference of $`D_nv`$ is $`2v_i`$ in the interior, and that of $`v`$ is $`2(\cosh h-1)v_i`$, so $`T_nv`$ is constant by symmetry. Its value at $`i=0`$ is $`\cosh(nh/2)\cosh(h/2)-n\sinh(nh/2)\sinh(h/2)`$, using $`\sum_i v_i=\sinh(nh/2)/\sinh(h/2)`$. Testing against the positive Perron vector of $`D_n`$ gives (4). When $`h\to0`$ and $`\liminf nh>\kappa_*`$, the left side exceeds one eventually.

## Transferring the subcritical range to the conjugates

Fix $`0<\kappa<\kappa'<\kappa_*`$. For $`nh\le\kappa`$, (4) holds at $`h'=\kappa'/n`$ since $`\tanh(h'/2)\le h'/2`$. As $`(\cosh h-1)/(\cosh h'-1)\le(\kappa/\kappa')^2`$, convex combination with $`I`$ gives $`T_n\ge\delta I`$, $`\delta=1-(\kappa/\kappa')^2`$.

Choose an integer $`R\ge2m`$. Modify $`c'_j`$ into $`c'_j/(1-|j|/(R+1))`$ for $`1\le |j|\le m`$, keeping $`c'_0=1`$. The change of the Toeplitz matrix has operator norm at most its maximum absolute row sum, at most $`2\varepsilon m^3/R`$ by $`\sum_{j=1}^m j^2\le m^3`$. Since $`\varepsilon m^2\ll_{\kappa}1`$, we can choose $`R=O_\kappa(m)`$ so the perturbation is at most $`\delta/2`$. Subtract $`(\delta/2)I`$ and represent the remaining positive semidefinite Toeplitz matrix by an even positive measure as above. Convolve with the order-$`R`$ Fejér kernel of multipliers $`(1-|j|/(R+1))_+`$, then add the constant $`\delta/2`$. The resulting even trigonometric density $`f`$ has Haar mean one, degree at most $`R`$, lower bound $`\delta/2`$ and moments $`c'_j`$ through $`m`$. Positivity gives $`|\hat f_j|\le1`$.

For $`R+m\le N/2`$ put $`\tau=\sqrt{6(R+m)\ln(2N)/N}`$. Each discrepancy between the Haar and node averages of $`f c_j`$ for $`0\le j\le m`$ is at most $`(2R+1)\tau`$ by the empirical Fourier bound, with $`c_0=1`$. Subtract the discrepancy at zero from the sampled density to normalize its node average. Each remaining moment error has absolute value at most $`2(2R+1)\tau`$. If $`m\tau\le1/64`$, the centered Gram inverse corrects these errors by addition of $`\sum b_jg_j`$ with $`\|b\|_1\le8m(2R+1)\tau`$. The total loss from the lower bound is at most $`(1+16m)(2R+1)\tau=O_\kappa(m^{5/2}\sqrt{\ln(2N)/N})`$.

Along any sequence $`h\to0`$, the degrees $`d`$ tend to infinity by Northcott. Dobrowolski's bound gives $`h^{-1}\ll(\ln(2d))^3`$ for Salem numbers, since $`h=\ln M(\beta)`$. Thus throughout $`(m+1)h\le\kappa`$ all preceding size requirements hold eventually, and the loss tends uniformly to zero. The final node density is at least $`\delta/4`$, which proves (2) on the actual conjugates. [Dobrowolski, On a question of Lehmer and the number of irreducible factors of a polynomial](https://doi.org/10.4064/aa-34-4-391-401).

The discrete cutoff is determined up to one integer. Define $`z=z(h)>0`$ by $`z\tanh(h/2)\tanh(zh/2)=1`$; the left side increases strictly and $`zh\to\kappa_*`$ as $`h\to0`$. For $`n\le z`$, put $`h'=zh/n`$. Concavity of $`\tanh`$ gives $`n\tanh(h'/2)\le z\tanh(h/2)`$, hence (4) gives $`T_n(h')\ge0`$. Convex combination with $`I`$ as above yields
```math
 T_n(h)\ge[1-(n/z)^2]I\ge[(z-n)/z]I.                                   \tag{5}
```
For every $`n=m+1\le\lfloor z\rfloor-1`$, put $`\delta=1/z\asymp h`$ and take $`R=\max(2m,\lceil4\varepsilon m^3 z\rceil)=O(h^{-2})`$. Then the adjustment of the Toeplitz matrix costs at most $`\delta/2`$. The empirical correction and normalization together cost $`O(h^{-4}\sqrt{\ln(2N)/N})=o(h)`$ by the same degree bound, uniformly for every such $`n`$. The resulting density is at least $`1/(4z)`$. Thus eventually along any sequence $`h\to0`$ the largest integer $`n=m+1`$ for which strictly positive weights attain this vector is either $`\lfloor z\rfloor-1`$ or $`\lfloor z\rfloor`$. Orders above $`z`$ already violate (4). When $`z`$ itself is integral, $`T_z`$ is singular; a nonzero null-vector polynomial of degree at most $`z-1`$ must vanish at each point of the symmetrized support. Strict positivity on the $`N`$ compact conjugates is then impossible since $`N>z-1`$ eventually.

For any fixed positive integer leading coefficient $`k`$, every integral prefix on the full circle has length at most $`C_k/\ln\beta`$ for sufficiently small $`\ln\beta`$. Together with the construction above, this gives the order of the longest prefix on the compact Salem conjugates along any sequence tending to one. [Upper bound and count of integral prefixes](the-maximum-length-and-number-of-integral-interlacing-prefixes.md).
