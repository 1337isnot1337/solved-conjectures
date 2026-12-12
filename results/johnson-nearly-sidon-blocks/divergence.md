# Why boundedly many blocks are impossible

This proves part 1 of the [theorem](README.md), including mixed signs. [Johnson](https://doi.org/10.5281/zenodo.24808802) gives the unsigned theorem at every order. We use his compression argument with signs and use zeros of an exponential polynomial to handle the reflected factors.

Assume to the contrary that for some fixed $`r+s=h\ge2`$ there are sets $`A`$ with $`n=|A|\to\infty`$, $`|S|\sim n^h/(r!s!)`$ for $`S=rA-sA`$, and at most a fixed number of blocks at step $`d\ge1`$. The step may vary. Negating $`S`$ preserves the number of blocks, so we may suppose $`r\ge1`$. Translate to put $`0\in A`$. Then $`A\subset S`$. Pass to a subsequence with a fixed number $`b`$ of blocks
```math
 S=\bigsqcup_{i=1}^b \{u_i+dk:0\le k\lt \ell_i\}.
```

## Compression

For each choice of input blocks $`i_1,\ldots,i_h`$ and output block $`j`$ realized by a signed sum of marks, impose the equation
```math
 \sum_{\nu=1}^h \epsilon_\nu x_{i_\nu}-x_j
  =\frac{\sum_{\nu=1}^h\epsilon_\nu u_{i_\nu}-u_j}{d},
```
with the first $`r`$ signs positive and the rest negative. The right hand side is an integer of magnitude at most $`(h+1)n^h`$ by using the actual within-block indices. The system is consistent by taking $`x_i=u_i/d`$. It has a real solution with $`|x_i|=O_{b,h}(n^h)`$. Indeed there are only finitely many coefficient matrices. Set nonpivot variables to zero and solve on an invertible minor of full rank, using zero for the rank-zero system.

Now $`\phi(u_i+dk)=x_i+k`$ preserves every signed sum of marks into $`S`$. No injectivity of this map is needed. Give each $`\phi(a)/n^h`$ mass $`1/n`$ for $`a\in A`$, forming a probability measure $`\mu_n`$. It has uniformly bounded support. Along a subsequence it tends weakly to a compactly supported probability $`\mu`$, with $`x_i/n^h\to y_i`$ and $`\ell_i/n^h\to \lambda_i`$.

Set $`c=r!s!`$. The distribution of the sum of $`r`$ independent samples minus $`s`$ more from $`\mu_n`$ differs in total variation by $`o(1)`$ from putting mass $`c/n^h`$ at each $`\phi(v)/n^h`$ for $`v\in S`$. In fact there are $`M=\binom{n+r-1}{r}\binom{n+s-1}{s}`$ pairs of multisets. Before applying $`\phi`$, padding each to $`c`$ orderings costs total mass $`(cM-n^h)/n^h`$, and retaining just one multiset pair per value costs $`c(M-|S|)/n^h`$. Both tend to zero. Merging image points cannot increase the discrepancy.

By Riemann sums the limiting signed convolution therefore has density
```math
 g(t)=c\sum_{i=1}^b \mathbf1_{[y_i,y_i+\lambda_i]}(t)
```
almost everywhere. The intervals may overlap. This is a finite step density of mass one.

## A disc with exactly one zero

Let $`F(z)=\int e^{zt}\,d\mu(t)`$ and $`G(z)=\int e^{zt}g(t)\,dt`$. These are entire by compact support. Then
```math
 G(z)=F(z)^r F(-z)^s,\qquad
 H(z)=zG(z)=c\sum_i\left(e^{(y_i+\lambda_i)z}-e^{y_i z}\right).
```
Since $`G(0)=1`$, $`H`$ has a simple zero at zero. Fix a small closed disc about zero containing no other zeros, with none on the boundary.

There are arbitrarily large positive $`T`$ along which $`e^{\mathrm i T a}\to1`$ simultaneously for every exponent $`a`$ in this finite list. Indeed take a convergent subsequence of the vectors of all these phases at integer times in a compact torus. Differences of widely separated times of this subsequence give the claim. Thus $`H(z+\mathrm i T)`$ converges uniformly to $`H(z)`$ on the disc. By Rouché's theorem, for a sufficiently large such $`T`$ the disc translated by $`\mathrm i T`$ contains exactly one zero of $`H`$ with multiplicity. It avoids zero itself, so the same holds for $`G`$.

But the negative of this translated disc is also its complex conjugate. Since $`F(\overline z)=\overline{F(z)}`$, the number of zeros of $`F`$ there equals that in the translated disc, say $`k`$, with multiplicity. Thus $`G`$ has $`rk+sk=hk`$ zeros in the translated disc. This cannot be one.
