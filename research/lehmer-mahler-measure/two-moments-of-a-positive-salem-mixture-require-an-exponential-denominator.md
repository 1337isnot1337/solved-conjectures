# Two moments of a positive Salem mixture require an exponential denominator

Let $F$ be the totally real trace field of a Salem number $\eta>1$, of degree $n=[F:\mathbb Q]$. Choose any two or more distinct positive integers $j$ with $j\log\eta\le V$, where $V$ is fixed. Write $u_j=\eta^j+\eta^{-j}$. Choose weights $c_j\in F$ positive at every real embedding, with $\sum_j c_j=1$. Consider just the first two Chebyshev moments
```math
z_1=\sum_j c_j u_j,\qquad z_2=\sum_j c_j (u_j^2-2).
```
Let $\mathfrak a$ be the least common denominator ideal of $z_1,z_2$. Along any such sequence of growing trace degrees,
```math
\liminf_{n\to\infty}\frac{\log N\mathfrak a}{n}\ge c_*,
\qquad 4c_*\exp(4c_*)=3-2\sqrt 2,\qquad c_*>0.036.
```
The number of inputs and all the weights may vary with the field. This bound on two observables also applies when the number of powers being averaged tends to infinity. The [bound using the full list of moments](integral-bases-on-the-entire-fixed-reciprocal-trace-window.md) gives a stronger dependence on the number of inputs when those additional moments are available. Neither bound controls the number of original integral powers.

## The variance and its finite denominator

Set $C_2(x)=x^2-2$. The difference
```math
D=z_2-C_2(z_1)=\sum_j c_j(u_j-z_1)^2
```
is strictly positive in every embedding of $F$. Indeed embeddings are injective, the power traces are distinct, and all weights are strictly positive. Its denominator ideal divides $\mathfrak a^2$. Arithmetic–geometric mean at the real embeddings therefore gives
```math
\frac{1}{n}\mathop{\mathrm{Tr}}_{F/\mathbb Q}D
\ge |N_{F/\mathbb Q}D|^{1/n}\ge \exp(-2\lambda),
\qquad \lambda=\frac{\log N\mathfrak a}{n}.
```

Both $z_1,z_2$ exceed two at the distinguished real place. All their other images lie in $[-2,2]$, by convexity. This singles out the distinguished embedding and forces each element to generate $F$, since every embedding of a proper subfield has at least two extensions to this totally real field. Equality with either endpoint at any compact embedding is impossible by injectivity. For $z=z_1$ or $z_2$ the reciprocal roots defined by $Y+Y^{-1}=z$ thus have degree $d=2n$, as the quadratic is nonsplit at a compact place. There are exactly $d-2$ unit-circle conjugates and two positive real exceptional ones of moduli between $e^{-2V}$ and $e^{2V}$.

Let $P$ be the primitive integer minimal polynomial of a reciprocal root, with positive leading coefficient $a$. Then $a=N\mathfrak d(z)$, the norm of the denominator ideal of $z$, so $\log a\le n\lambda$. Indeed $\prod_{\sigma:F\hookrightarrow\mathbb R}(Y^2-\sigma(z)Y+1)$ is its monic minimal polynomial over the rationals. At each rational prime the nonarchimedean Gauss norm of a monic factor is $\max(1,|\sigma(z)|_p)$, now taking embeddings into the algebraic closure of the local field. Multiplicativity and the local degree weights give $p^{v_p(N\mathfrak d(z))}$ for the norm of the product. Clearing its coefficients primitively costs exactly that prime power.

## Quantitative angular moments

Write $K=d-2$ and $v_1,\ldots,v_K$ for the compact roots. We use the discriminant and the logarithmic Fourier expansion underlying quantitative equidistribution. [Bilu's discriminant argument as described by Zannier](https://ricerca.sns.it/retrieve/fd4a200f-a31e-49ca-b8d7-8efb5ec3cf31/1-s2.0-S0723086917300609-main.pdf#page=19).

Since the absolute discriminant of $P$ is at least one, and each distance involving an exceptional root is at most $2e^{2V}$,
```math
-\sum_{i\ne j}\log |v_i-v_j|
\le (2d-2)\log a+2(2d-3)(\log2+2V).
```
Put $r=1-1/d$. The identity $|1-rv|^2=(1-r)^2+r|1-v|^2$ on the circle bounds the smoothed off-diagonal energy by the preceding expression plus $-K(K-1)\log(r)/2$. The diagonal contributes $K\log d$. Expanding the smoothed kernel as an absolutely convergent Fourier series gives
```math
\sum_{m\ge1}\frac{r^m}{m}
 \left|K^{-1}\sum_{i=1}^K v_i^m\right|^2
 \le \frac{(2d-2)\log a+2(2d-3)(\log2+2V)}{K^2}
 +\frac{\log d}{K}-\frac{K-1}{2K}\log r .
```
Along a subsequence with $\lambda$ bounded, the right side is at most $\lambda+o(1)$. For $m=1,2$ put $C_m(Y+Y^{-1})=Y^m+Y^{-m}$. Adding back the two exceptional roots costs $O_V(1/n)$ in the normalized trace, and $K/n\to2$. It follows that
```math
\left|n^{-1}\mathop{\mathrm{Tr}}_{F/\mathbb Q}C_m(z)\right|
\le 2\sqrt{m\lambda}+o(1).
```
Apply this with $m=1$ to $z_2$ and $m=2$ to $z_1$. Every finite subsequential limit $L$ of $\lambda$ satisfies $\exp(-2L)\le2(1+\sqrt2)\sqrt L$. Squaring and using monotonicity gives the stated $`c_*`$. The source of the lower bound is the totally positive variance that these two moments must encode at every real place.
