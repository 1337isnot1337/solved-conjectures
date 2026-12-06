# Sharpness of square-root block width for torus sampling

There are monic irreducible reciprocal integer polynomials $`G(T)=F(T,T^N)`$ in three coefficient blocks of width $`O(\sqrt N)`$, with $`F`$ quadratic in $`Y`$, for which $`m(F)-m(G)`$ stays bounded below by an absolute positive constant. More generally examples with block width $`O(w)`$ have difference $`\gg w^2/N`$ whenever $`w=o(N)`$ and $`\log(N/w)=o(w)`$, along powers of two $`N`$. Thus the [uniform comparison on growing blocks](a-mahler-gap-for-growing-blocks-in-arbitrary-reciprocal-signatures.md) has the correct dependence in this range. The examples use large coefficients and positive logarithmic measures that can be made arbitrarily large.

## A reciprocal section with a highly concentrated logarithmic singularity

First use an integer $`n>2w+2`$ and the symmetric set
```math
 E=\{0,\ldots,w\}\ \cup\ \{n\}\ \cup\ \{2n-w,\ldots,2n\}.
```
Put $`m_0=|E|-1=2w+2`$ and $`c_j=\prod_{l\in E,\ l\ne j}(j-l)^{-1}`$. Symmetry gives $`c_{2n-j}=c_j`$ since $`m_0`$ is even. Define
```math
 A(X)=\sum_{j=0}^w c_j X^j,\qquad
 F_0(X,Y)=A(X)+c_nY+A(X^{-1})Y^2,\qquad
 G_0(T)=F_0(T,T^n)=\sum_{j\in E}c_jT^j .
```
For real $`t`$ one has
```math
 |G_0(e^{it})|\le\frac{|t|^{m_0}}{m_0!}.
```
Indeed the convolution on the positive real half-line of the $`|E|`$ functions $`e^{ijt}`$ has absolute value bounded by the convolution of the same number of constant functions one, equal to $`t^{m_0}/m_0!`$. Its Laplace transform is $`\prod_{j\in E}(z-ij)^{-1}`$. Partial fractions give its inverse transform as $`i^{-m_0}\sum_j c_j e^{ijt}`$. Negative $`t`$ follows by conjugation. The same identity, or polynomial interpolation at the nodes, gives an exact zero of order $`m_0`$ at $`T=1`$.

Set $`B(x)=\max(|A(x)|,|c_n|,|A(x^{-1})|)`$. Since $`|c_n|=\prod_{j=0}^w(n-j)^{-2}\ge n^{-m_0}`$, the normalized section $`g=|G_0|/B`$ satisfies
```math
 g(e^{it})\le 4^{-m_0}\qquad
 \left(|t|\le \frac{m_0}{4en}\right)
```
by $`m_0!\ge(m_0/e)^{m_0}`$. The corresponding independent-torus sublevel $`U(v)`$ of $`|F_0|/B`$ is at most $`C\sqrt v`$, and its difference from the section sublevel $`V(v)`$ has modulus at most $`Cw/n`$ for $`w\ge1`$. These are the fiber and grid estimates in the comparison. With $`v_0=(w/n)^2`$, the contribution of $`V`$ below $`v_0`$ to the logarithmic integral is at least
```math
 \frac{m_0}{4\pi e n}\max\big(0,m_0\log4+\log v_0\big).
```
The integral of $`U(v)\,dv/v`$ on the same range is $`O(w/n)`$. Above $`v_0`$ the grid discrepancy costs $`O((w/n)\log(2n/w))`$, since both sublevel functions equal one at three. Cancellation of the means of $`\log B`$ therefore gives
```math
 m(F_0)-m(G_0)\ge c\,w^2/n-C(w/n)\log(2n/w)
```
with absolute positive constants $`c,C`$. This controls the full difference in Mahler measures, including the contribution away from the singular arc.

## Monicity and irreducibility in the same three blocks

Take $`N`$ a power of two and set $`n=N-1`$. Clear the denominators of $`F_0,G_0`$ by a common positive integer $`D`$. For positive multiples of four $`H`$ put
```math
 F_H(X,Y)=Y^2+1+HD\,X F_0(X,Y/X),\qquad
 G_H(T)=T^{2N}+1+HD\,T G_0(T).
```
Since $`n=N-1`$, $`G_H=F_H(T,T^N)`$. It is monic, integral, reciprocal, and its two outer blocks have width at most $`w+1`$, with just one coefficient in the middle block. The polynomial $`G_H(T+1)`$ is congruent to $`T^{2N}`$ modulo two, because $`2N`$ is a power of two. Its constant coefficient is $`G_H(1)=2`$. Eisenstein at two proves irreducibility over the rationals.

For each fixed $`n,w`$, as $`H\to\infty`$ the polynomials $`G_H/(HD)`$ converge coefficientwise to $`TG_0`$. Univariate Mahler measure is continuous on nonzero polynomials of bounded degree, including when the leading coefficient vanishes in the limit. The same conclusion for $`F_H/(HD)`$ follows by first taking the univariate fiber measure. Its middle coefficient is the fixed nonzero $`c_n`$, so on each fiber the logarithmic measure is at least $`\log(|c_n|/2)`$ by the quadratic coefficient bound. The coefficient sum bounds it above uniformly in $`H`$ for fixed $`n,w`$. Dominated convergence applies. The limiting torus measure is $`m(F_0)`$ because the substitution $`(X,Y)\mapsto(X,Y/X)`$ preserves Haar measure. Thus choose $`H`$ sufficiently large at each $`N,w`$ to retain the lower bound to any prescribed positive accuracy. At $`w=\lfloor\sqrt N\rfloor`$ the error stays positive, and for $`\sqrt N=o(w)`$ in the stated range it tends to infinity. The construction concerns the accuracy of torus sampling; it leaves open sharper bounds restricted to sections of small measure.
