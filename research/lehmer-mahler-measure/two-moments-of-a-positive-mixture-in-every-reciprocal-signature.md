# Two Chebyshev moments of a positive mixture in every reciprocal signature

Let $`\eta`$ be a reciprocal algebraic unit of infinite order, with no root of unity among the quotients of its distinct conjugates. Put $`E=\mathbb Q(\eta)`$, $`F=\mathbb Q(\eta+\eta^{-1})`$, $`d=[E:\mathbb Q]=2n`$ and $`H=d h(\eta)`$, where $`h`$ is logarithmic Weil height. Fix $`V>0`$. Choose at least two distinct positive integers $`j`$ with $`jH\le V`$ and a root of unity $`\zeta_j\in E`$ of relative norm one for each. Put
```math
u_j=\zeta_j\eta^j+(\zeta_j\eta^j)^{-1},\qquad
z_a=\sum_j c_j C_a(u_j),\qquad C_a(Y+Y^{-1})=Y^a+Y^{-a}.
```
Here $`c_j\in F`$, $`\sum_j c_j=1`$, and every image of each $`c_j`$ under an embedding into $`\mathbb C`$ is positive real. The number of levels, phases and weights may vary with the field. The saturated generator of any reduced reciprocal unit line satisfies the hypotheses on $`\eta`$. [The integral trace levels in a fixed window](integral-bases-on-the-entire-fixed-reciprocal-trace-window.md#allowing-the-grid-denominators-to-growing-depth).

Let $`\mathfrak a_k`$ be the least common multiple of the denominator ideals of $`z_k,z_{2k}`$ in $`F`$. Along every such sequence with $`n\to\infty`$,
```math
\liminf\frac{\log N\mathfrak a_2}{n}\ge c_*,
\qquad 4c_*\exp(4c_*)=3-2\sqrt2,\qquad c_*>0.036 .
```
The same bound holds for $`\mathfrak a_1`$ when $`F`$ has a nonreal embedding. When $`F`$ is totally real, it holds for $`\mathfrak a_1`$ whenever both $`z_1,z_2`$ have an image outside $`[-2,2]`$. In particular it holds for positive untwisted Salem powers. These conditions concern the two measured averages. They allow arbitrarily many different integral powers in the underlying window. [The direct Salem proof](two-moments-of-a-positive-salem-mixture-require-an-exponential-denominator.md).

## Degrees of the two measured traces

Write $`g(z)`$ for the logarithm of the larger modulus of the roots of $`Y^2-zY+1`$ and $`G(z)=\sum_{\sigma:F\hookrightarrow\mathbb C}g(\sigma z)`$. The sublevel sets of $`g`$ are filled confocal ellipses with foci $`\pm2`$, including their common limiting segment. Let $`J`$ be the largest selected $`j`$ and $`t=\eta+\eta^{-1}`$. For $`\tau`$ extending $`\sigma`$ to $`E`$, we have $`g(\sigma t)=|\log|\tau \eta||`$ and $`G(t)=H`$. The images of $`C_a(u_j)`$ at $`\sigma`$ lie in the ellipse at level $`aJg(\sigma t)`$. Convexity and positivity give
```math
G(z_a)\le aJH\le aV .
```
For either root $`\beta`$ above $`z_a`$ we also have the exact identity
```math
2h(\beta)=\frac{\log N\mathfrak d(z_a)+G(z_a)}{n},
```
where $`\mathfrak d`$ denotes the denominator ideal. At every place aggregate the two roots, which are mutual inverses and have equal global heights. Their archimedean positive log moduli sum to $`g`$, and the nonarchimedean positive log moduli sum to $`\log^+|z_a|_v`$. This holds also when the quadratic splits. [Finite-place normalization](integral-bases-on-the-entire-fixed-reciprocal-trace-window.md#allowing-the-grid-denominators-to-growing-depth).

Consider a subsequence with $`\lambda=n^{-1}\log N\mathfrak a_k`$ bounded. If $`G(z_a)>0`$ and $`a\in\{k,2k\}`$, then the degree of $`\beta`$ tends to infinity. Otherwise Northcott's theorem gives a finite set for $`\beta`$ along a further subsequence, as its height is bounded. Its positive mean absolute archimedean log modulus equals $`G(z_a)/n`$, which tends to zero and cannot take only finitely many positive values. If $`F`$ is totally real, there is an embedding with $`|\sigma t|>2`$ since $`H>0`$. Above it $`\eta`$ and all roots of unity in $`E`$ have real images, the latter equal to $`\pm1`$. Each doubled level then exceeds two there, giving $`G(z_2),G(z_4)>0`$.

If $`F`$ has a nonreal embedding, let $`K=\mathbb Q(c_j:j\text{ selected})`$. It is a proper subfield of $`F`$ because all its embeddings have real image. Write $`\mu`$ for the relative norm-one torsion group in $`E`$ and $`L=K(\mu)`$. Uniformly in the weights,
```math
[K:\mathbb Q],\ [\mathbb Q(\mu):\mathbb Q]\ll H^2\log^{26}(3d^2).
```
Indeed $`[E:K]\ge4`$ supplies an embedding fixing $`K`$ taking $`\eta`$ to some $`y\ne \eta,\eta^{-1}`$. Equal positive heights and power reduction imply multiplicative independence of $`\eta,y`$. Their joint field has degree at most $`d^2/[K:\mathbb Q]`$, since both fields contain $`K`$. Apply the two-dimensional product-height bound. For $`\mathbb Q(\mu)`$ the same argument works with any conjugate outside the inverse pair, because this cyclotomic subfield is Galois. [Pontreau, Corollary I.1](https://www.impan.pl/shop/en/publication/transaction/download/product/82160#page=3).

In particular $`J[L:\mathbb Q]\ll_V\log^{52}(3d^2)`$ since $`JH\le V`$ and $`H\le V`$. Substitute a variable $`Y`$ for $`\eta`$ in $`z_a`$. The result is a Laurent polynomial over $`L`$ with nonzero extreme coefficients at $`\pm aJ`$. Subtracting its value $`z_a`$ and clearing negative powers gives
```math
[\mathbb Q(z_a):\mathbb Q]\ge \frac{d}{2aJ[L:\mathbb Q]}\longrightarrow\infty
```
for each fixed $`a`$. This argument includes traces of zero excursion. It also proves that
```math
D=z_{2k}-C_2(z_k)
=\sum_j c_j C_k(u_j)^2-\left(\sum_jc_j C_k(u_j)\right)^2
```
is nonzero for large $`n`$. Its extreme coefficient at $`2kJ`$ is $`c_J(1-c_J)\zeta_J^{2k}\ne0`$ and its width $`4kJ`$ is smaller than $`[E:L]`$. For totally real $`F`$, the distinct traces $`C_k(u_j)`$ are distinct at every embedding, since equality would identify two different powers of $`\eta`$ up to torsion and inversion. In this case $`D`$ is strictly positive at each embedding.

## Variance at the complex embeddings

For any $`\sigma`$ write $`v_j=\sigma C_k(u_j)`$ and $`w_j=\sigma c_j`$. The $`w_j`$ form a probability vector. We have $`|v_j|\le 2\cosh(kV)`$ and $`|\mathop{\mathrm{Im}}v_j|\le 2\sinh(kJg(\sigma t))`$. Replacing $`v_j`$ by its real part in the variance changes the result by at most $`O_{V,k}(\max_j|\mathop{\mathrm{Im}}v_j|)`$, by expansion of its two squares. The resulting real variance is nonnegative. As $`J\sum_\sigma g(\sigma t)\le V`$, summing the errors gives
```math
\sum_\sigma \bigl(|\sigma D|-\mathop{\mathrm{Re}}\sigma D\bigr)=O_{V,k}(1).
```
Since $`D\ne0`$ and $`\mathfrak a_k^2D`$ is integral as a fractional ideal, AM–GM and the ideal norm give
```math
\frac{\mathop{\mathrm{Tr}}_{F/\mathbb Q}D}{n}
\ge |N_{F/\mathbb Q}D|^{1/n}-O_{V,k}(1/n)
\ge \exp(-2\lambda)-O_{V,k}(1/n).
\tag{1}
```

## Reflected roots and the trace upper bound

Take $`z=z_k`$ or $`z_{2k}`$ and $`\beta+\beta^{-1}=z`$. Let $`b`$ be its growing degree, $`A`$ the positive leading coefficient of its primitive integer minimal polynomial, and $`\beta_i`$ its conjugates. Reflect the outside roots into the disk by $`w_i=\beta_i/\max(1,|\beta_i|)^2`$. The inequality
```math
|\beta_i-\beta_j|\le\max(1,|\beta_i|)\max(1,|\beta_j|)\,|1-w_i\overline{w_j}|
```
is equality when the roots lie on opposite sides of the circle. For two roots inside use $`|1-x\bar y|^2-|x-y|^2=(1-|x|^2)(1-|y|^2)\ge0`$, and for two roots outside apply this after reflection. The nonzero integer discriminant and the identity $`b h(\beta)=\log A+\sum_i\log^+|\beta_i|`$ thus give
```math
-\sum_{i\ne j}\log|1-w_i\overline{w_j}|\le 2b(b-1)h(\beta).
```
For $`\rho=1-1/b`$ and $`|x|\le1`$ we have $`|1-\rho x|^2\ge \rho|1-x|^2`$. Add the diagonal terms, bounded individually by $`\log b`$, and expand the absolutely convergent logarithmic series. Then
```math
\sum_{m\ge1}\frac{\rho^m}{m}\left|\frac{1}{b}\sum_iw_i^m\right|^2
\le 2h(\beta)+\frac{\log b}{b}-\frac12\log \rho
\le \lambda+o(1).
```
For fixed $`m`$, $`\beta_i^m+\beta_i^{-m}`$ differs from $`2\mathop{\mathrm{Re}}(w_i^m)`$ by at most $`2\sinh(m|\log|\beta_i||)`$. The mean of $`|\log|\beta_i||`$ is precisely $`G(z)/n`$ by restriction of embeddings to $`\mathbb Q(z)`$, without any assumption that the two reciprocal roots are conjugate. Each term is at most $`G(z)\le 2kV`$. Consequently
```math
\left|\frac{\mathop{\mathrm{Tr}}_{F/\mathbb Q} C_m(z)}n\right|
\le 2\sqrt{m\lambda}+o(1).
```
Apply this for $`m=1`$ to $`z_{2k}`$ and for $`m=2`$ to $`z_k`$. Combining with (1) shows that every finite subsequential limit $`\lambda_0`$ satisfies $`\exp(-2\lambda_0)\le2(1+\sqrt2)\sqrt{\lambda_0}`$. Squaring and using monotonicity gives the claimed lower bound on the common denominator.

## The first moment of a box of powers

Uniform weights on a progression, or on a product of progressions, permit a stronger estimate on the first moment alone. Choose $`A=\zeta\eta^a`$ and $`B_i=\omega_i\eta^{s_i}`$ with $`\zeta,\omega_i\in\mu`$, $`a,s_i\ge1`$ and $`m_i\ge2`$ for $`1\le i\le r`$. Suppose $`(a+\sum_i(m_i-1)s_i)H\le V`$. In this section put $`J=\lfloor V/H\rfloor`$. Let $`M=\prod_i m_i`$ and let $`S\in\mathcal O_F`$ be the sum of the traces $`x+x^{-1}`$ over the $`M`$ choices of $`x=A\prod_iB_i^{k_i}`$, $`0\le k_i\lt m_i`$, retaining multiplicities. Then
```math
n\log M-O_V\bigl((r+1)\sqrt n\log(2n)\bigr)
\le \log N\mathfrak d(S/M)\le n\log M .
```
The loss is $`o(n)`$ even when the number of factors grows, because $`r\le J`$ and Dobrowolski's bound gives $`1/H=O(\log^3(2d))`$. This includes repeated averaging by the same two-point distribution, with its binomial multiplicities. [Dobrowolski, Theorem 1](https://doi.org/10.4064/aa-34-4-391-401).

To see the cancellation in the arithmetic mean, reverse all the geometric series in the inverse terms. With $`B_*=\prod_i B_i^{m_i-1}`$ this gives
```math
S=(A B_*)^{-1}(1+A^2 B_*)\prod_{i=1}^r\frac{1-B_i^{m_i}}{1-B_i}.
```
All the numerator endpoints have the form $`1-\omega\eta^\ell`$ with $`\omega\in\mu`$ and $`1\le\ell\le 2J`$. Each denominator is a nonzero algebraic integer. For these positive exponents $`\omega\eta^\ell`$ generates $`E`$, since taking the order of $`\omega`$ as a power recovers a power of the reduced unit $`\eta`$. Its logarithmic Mahler measure is at most $`2V`$. The endpoint determinant bound gives $`\log|N_{E/\mathbb Q}(1-\omega\eta^\ell)|\ll_V \sqrt n\log(2n)`$. In particular $`S\ne0`$, and $`2\log|N_{F/\mathbb Q}S|=\log|N_{E/\mathbb Q}S|\ll_V(r+1)\sqrt n\log(2n)`$. The denominator of $`S/M`$ in $`F`$ equals $`(M)/(M,S)`$, giving the estimate. [Endpoint norm and confluent Vandermonde proof](how-short-a-cycle-must-be-to-exceed-the-mahler-rate.md#the-value-at-one-of-a-powered-polynomial).

There is one ideal bounding the cancellation in every such box, even if the box is chosen separately at each prime. In $`\mathcal O_E`$ set
```math
\mathfrak c=\prod_{\omega\in\mu}\prod_{\ell=1}^{2J}
(1-\omega\eta^\ell)^{J+1}.
```
Every $`(M,S)\mathcal O_E`$ divides $`(S)\mathcal O_E`$, which divides $`\mathfrak c`$ by the displayed factorization with $`r+1\le J+1`$ numerator factors. Moreover $`\log N\mathfrak c\ll_V|\mu|J(J+1)\sqrt n\log(2n)=o(n)`$. Indeed $`\varphi(|\mu|)=[\mathbb Q(\mu):\mathbb Q]\ll_V\log^{26}(3d^2)`$ by the Galois subfield argument above, and $`|\mu|\le2\varphi(|\mu|)^2`$. Thus the least common multiple in $`F`$ of the cancellation ideals $`(M,S)`$ has log norm at most $`\tfrac12\log N\mathfrak c=o(n)`$.
