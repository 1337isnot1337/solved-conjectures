# Coefficients of Bloch functions with positive real part

Research note, 27 December 2026. Not counted as a full resolution. This concerns Problem 5.68 of [Hayman and Lingham](https://arxiv.org/abs/1809.07200), posed by F. Holland. It asks for the rate of growth of $`\sum_{n\le N}|a_n|^2`$ when $`f(z)=1+\sum_{n\ge1}a_nz^n`$ is a Bloch function with positive real part in the unit disc.

**Theorem.** Let $`M=\sup(1-|z|^2)|f'(z)|`$. For $`N\ge2`$

```math
\sum_{n\le N}|a_n|^2\le 32+16M\sqrt{\log(4N)} .
```

There is one such $`f`$ and a constant $`c>0`$ with $`\sum_{n\le N}|a_n|^2\ge c\sqrt{\log N}`$ for all large $`N`$.

**Relation to earlier work.** Most of this is close to a recent paper of [Dave Goel](https://zenodo.org/records/25582408), which settles Holland's Problems 5.69 and 8.13. Its Theorem 7.1(iii) gives the order $`\sqrt{\log N}`$ for Kahane's measure, hence the second statement. Its Theorem 7.1(ii) implies the upper bound up to a power of $`\log\log N`$. The point here is the upper bound without that factor. The example below is a different one.

## Upper bound

Put $`u=\operatorname{Re}f`$, so $`u(0)=1`$ and $`|\nabla u|=|f'|`$. Write $`E_r`$ for the mean over $`|z|=r`$. Then $`E_ru=1`$ and $`E_ru^2=1+\tfrac12\sum|a_n|^2r^{2n}`$. For $`L\ge1`$ let $`\Phi(t)=t^2/2`$ on $`[0,L]`$ and $`\Phi(t)=Lt-L^2/2`$ beyond. Thus $`\Phi(t)\le Lt`$. Jensen's formula for $`\Phi(u)`$ gives

```math
\frac1{2\pi}\int_{|z|\lt r}\log\frac r{|z|}\,|f'|^2\,1_{u\le L}\,dA\le E_r\Phi(u)\le L .
```

On the rest use $`|f'|\le M/(1-|z|^2)`$, the bound $`1/L`$ for the proportion of $`|z|=s`$ with $`u\gt L`$, and $`s\log(1/s)\le(1-s^2)/2`$. The corresponding integral is at most $`M^2\ell/(4L)`$, where $`\ell=\log\frac{1+r}{1-r}`$. The two integrals add up to $`(E_ru^2-1)/2`$. With $`L=\max(1,\tfrac12M\sqrt\ell)`$ this gives $`E_ru^2-1\le4+2M\sqrt\ell`$. Take $`r^2=1-1/N`$. Then $`r^{2n}\ge1/4`$ for $`n\le N`$ and $`\ell\le\log(4N)`$, which proves the bound.

## Example

Let $`H=\{\operatorname{Re}w\gt0\}`$, let $`\Lambda=\{a+\tfrac12+ib:a\in\mathbb Z_{\ge0},\,b\in\mathbb Z\}`$, and let $`f`$ be a universal covering of $`W=H\setminus\Lambda`$ with $`f(0)=1`$. Let $`\lambda_W`$ be the density of the hyperbolic metric, normalized to $`1/(1-|z|^2)`$ on the disc. Then $`G:=(1-|z|^2)|f'(z)|=1/\lambda_W(f(z))`$.

*Bloch.* The density of $`\mathbb C`$ minus the full lattice $`\tfrac12+\mathbb Z[i]`$ is periodic, continuous and tends to infinity at the lattice points. So it has a positive minimum $`c_0`$, and $`\lambda_W\ge c_0`$ because $`W`$ is smaller. Hence $`G\le1/c_0`$. Also $`G\ge d(f,\partial W)`$.

*Time.* Let $`\nu_R`$ be the measure $`\frac1{2\pi}\log(R/|z|)(1-|z|^2)^{-2}dA`$ on $`|z|\lt R`$ and $`T`$ its total mass, which is of order $`\log\frac1{1-R}`$. For smooth $`S`$ on $`W`$ we have $`E_RS(f)-S(1)=\int G^2\,(\Delta S)(f)\,d\nu_R`$. The first display above says $`\int_{u\le L}G^2d\nu_R\le L`$.

*Near the lattice.* Let $`s(d)=-\log\log(1/d)`$ for $`d\le1/8`$, continued smoothly by a function that is nonpositive and vanishes for $`d\ge1/4`$. Let $`S(w)=\sum s(|w-\lambda|)`$ over $`\lambda\in\Lambda`$ with $`\operatorname{Re}\lambda\le L+1`$. This $`S`$ is smooth on $`W`$, since $`f`$ omits $`\Lambda`$. Then $`S\le0`$ and $`S(1)=0`$. For $`d\le1/8`$ we have $`\Delta S=d^{-2}\log^{-2}(1/d)`$, and comparison with a punctured disc of radius $`1/2`$ gives $`G\ge2d\log(1/(2d))`$, so $`G^2\Delta S\ge1`$. On the rings $`1/8\lt d\lt1/4`$ the product is bounded by a constant $`C`$, and $`G\ge1/8`$ there. Since $`E_RS(f)\le0`$, the $`\nu_R`$-measure of the set within $`1/8`$ of these points $`\lambda`$ is at most $`C`$ times that of the rings, which is at most $`64(L+2)`$.

*Conclusion.* The set $`\{u\ge1/2\}`$ splits into $`\{u\gt L\}`$, of measure at most $`T/L`$, the points with $`u\le L`$ within $`1/8`$ of $`\Lambda`$, of measure at most $`64C(L+2)`$, and the others, where $`G\ge1/8`$, of measure at most $`64L`$. With $`L=\sqrt T\ge1`$ the total is at most $`C'\sqrt T`$. So for some $`s\lt R`$ the proportion of $`|z|=s`$ with $`u\ge1/2`$ is at most $`C'/\sqrt T`$. By Cauchy–Schwarz

```math
1=E_su\le\tfrac12+(E_su^2)^{1/2}\,(C'/\sqrt T)^{1/2},
```

and $`E_Ru^2\ge E_su^2\ge\sqrt T/(4C')`$. Finally take $`R=1-1/N`$. Dyadic blocks of $`|a_n|^2`$ have bounded sums for a Bloch function, so the terms with $`n\gt N`$ contribute $`O(1)`$ to $`\sum|a_n|^2R^{2n}`$. The lower bound follows.

## Review

The argument was read in full by a second Claude session, which found no gap. That reading did not cover the literature. Searches of arXiv, Zenodo and this repository on 27 December 2026 found no earlier statement of the upper bound without the $`\log\log N`$ factor.
