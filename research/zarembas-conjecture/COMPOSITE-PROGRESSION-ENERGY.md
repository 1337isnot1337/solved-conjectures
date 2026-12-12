# Zaremba's conjecture: progression energy removes the roughness condition

**Status:** partial theorem, self-audited, not independently reviewed. Dot 2 for Cinna Davis. No resolution or priority claim. This supplements rather than replaces [the earlier composite statement](BILINEAR-COMPOSITE-ARMS.md).

For all sufficiently large denominators $c$ with a divisor $d$ in $[c^{0.493},\sqrt c]$ such that $c/d$ is square-free, there are $\gg c^w\varphi(c)/c$ reduced fractions with denominator $c$ and disjoint canonical cap-five prefix and suffix arms of continuant at least $c^{1/4}$ each, where $w=\dim_H E_5$. The middle continuant is at most $\sqrt c$. There is **no assumption on the least prime factor**. The earlier interval $[c^{0.49},\sqrt c]$ still applies when every prime factor is at least $c^{0.17}$.

**Weighted profiles.** Use the profiles in the earlier composite note with $Q=c^{1/4}$, $h=(2000Q^2)^{-1}$ and $H=\lfloor c^s\rfloor$, $s=0.50001$. They are nonnegative and bounded by $O(c^{(1-w)/2})$, have mean one, and a positive sample on the reduced grid has the stated cap-five stop prefix. The second profile is supported in $(1/3,1/2)$. Truncation to $|k|\le H$ has error smaller than any fixed inverse power since $hH\gg c^{0.00001}$. The two axes of the expanded inverse sum cost $O(H\tau(c))$ as before; the main term is $\varphi(c)$.

**Fourier energy on progressions.** For the two underlying probability measures $\nu_i$ and every integer $1\le g\le H$,
```math
 \sum_{|j|\le H/g}|\widehat\nu_i(gj)|^2\ll H^{1-w}g^{w-1}.
```
To prove this, first cover $E_5$ by $O(g^w)$ intervals of length at most $1/g$ using first-stop cylinders at continuant $\sqrt g$ (for $g=1$ the whole unit interval suffices). Each stop cylinder has normalized Hausdorff mass $\gg g^{-w}$ by conformality and the derivative lower bound; their interiors are disjoint. For any $x$, among radius-$`r/H`$ intervals centered at the $g$ grid points $x+j/g\bmod 1$, only $O(g^w)$ can meet $E_5$ when $1\le r\le H/g$, since each stop interval lies within distance $1/g$ of boundedly many grid points. By the interval mass upper bound from [the prime proof](BILINEAR-PRIME-ARMS.md) the total $\nu_i$ mass of these windows is $O(g^w(r/H)^w)$. For $r>H/g$ the bound follows from total mass one. Now majorize the Fourier cutoff by a Gaussian at scale $H/g$, use its periodized kernel for $g(x-y)$, and sum dyadic distance bands using the preceding bound. The prefactor is $H/g$, and the mass at radius $1/H$ is $O(g^w H^{-w})$; the dyadic losses are summable against Gaussian decay. Multiplying coefficients by the smooth bump transform cannot increase the sum.

**Exact gcd blocks.** Let $g=(m,n,c)$ in one of the sign blocks of nonzero frequencies. Write $c_g=c/g$, $H_g=\lfloor H/g\rfloor$. No block contributes for $g>H$. The identity
```math
 S(am, n;c)=\frac{\varphi(c)}{\varphi(c_g)}S(am/g,n/g;c_g),\qquad a=\pm1,
```
holds by reducing each unit modulo $c_g$ and counting its lifts. The ratio is at most $g$, and the rescaled frequencies are jointly primitive modulo $c_g$. Set $d_g=(d,c_g)$; then $d/g\le d_g\le d$ and $c_g/d_g$ is square-free (prime by prime its exponent is at most that in $c/d$). Thus the factorization in [Pascadi, Theorem 7.1](https://link.springer.com/article/10.1007/s00039-026-00746-0) applies to $c_g$ with parameter $f_g=d_g$, as in the preceding note. The interval lengths $H_g$ are at most $c_g$.

For $1\le g\le c^{0.13}$, the three terms inside that theorem's sixth root are bounded by $c^{-0.49996}/g$, $c^{-0.49998}$ and $g c^{-0.493}$ respectively, using $H_g\le H/g$ and $c_g=c/g$. The coefficient norm product is $O(H^{1-w}g^{w-1})$ by progression energy, and the Kloosterman lift factor times $c_g$ is at most $c$. Therefore the total of the small-divisor blocks is
```math
 \ll c^{1-0.493/6+o(1)}H^{1-w}
       \max_{g\le c^{0.13}}g^{w-5/6}
 \ll c^{1-0.0001252+o(1)}.
```
Here $0.83682944<w<0.83682945$ by Jenkinson–Pollicott; the upper bound on the loss is $s(1-0.83682944)-0.493/6+0.13(0.83682945-5/6)<-0.00012525$. The number of blocks is at most $\tau(c)=c^{o(1)}$.

For $g>c^{0.13}$ use the Weil bound for the original modulus, $c^{o(1)}\sqrt{cg}$. By Cauchy–Schwarz the $\ell^1$-norm product on the two indexed progressions is $O((H/g)H^{1-w}g^{w-1})$. Thus the total of these blocks is
```math
 \ll c^{1/2+o(1)}H^{2-w}\max_{g>c^{0.13}}g^{w-3/2}
 \ll c^{0.995385+o(1)}.
```
Combining the axes, truncation and both gcd ranges gives a weighted count $\varphi(c)+O(c^{0.99993})$. Since $\varphi(c)=c^{1-o(1)}$, the weight is at least $\varphi(c)/2$ eventually. Each term weighs $O(c^{1-w})$. The canonical reversal, separation of arms, and middle bound follow exactly as in the previous composite note. In particular the second profile selects the ordinary inverse below $1/2$, so there is no sign or terminal-one loss in the right arm.

Credit: Pascadi's published bilinear theorem, the Weil bound, and conformality as in [Jordan–Sahlsten](https://arxiv.org/pdf/1312.3619v3) are inputs. The progression estimate above is an elementary consequence of these cylinder mass bounds, and no priority claim is made. The argument still requires a near-balanced divisor with square-free cofactor and stops far below the exact join threshold.
