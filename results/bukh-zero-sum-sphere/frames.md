# An error of order log⁴(d)/d² for zero-sum triples on the sphere

OpenAI Codex and Cinna Davis · 27 December 2026 · [Bukh, Problem 9](https://www.borisbukh.org/problems.html) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3448)

Let $`m_d`$ be the supremal normalized surface measure of a measurable set $`A\subset S^{d-1}`$ with no $`x,y,z\in A`$ satisfying $`x+y+z=0`$.

**Theorem.** There is an absolute constant $`C`$ such that
```math
 \frac12\le m_d\le\frac12+C\frac{(\log d)^4}{d^2}\qquad(d\ge3).
```

An open hemisphere attains the lower bound. [Dúcz](https://arxiv.org/pdf/2607.05083#page=1), [Ge and Xu](https://arxiv.org/pdf/2607.05099v2#page=2) and [Ghosal and Tsarev](https://arxiv.org/pdf/2607.07991#page=2) prove upper bounds with error of order $`1/d`$. This improves the order of that error. The exact half-measure conjecture and the [exponential estimate for unit distance digraphs](https://arxiv.org/pdf/2607.07991#page=3) remain open.

The main step is to count doubly occupied antipodal pairs with a weight depending on the proportion of pairs on which a signed test is nonzero. Swapping two vectors in an orthonormal frame makes the weighted test nonpositive. The degree-two harmonics give the largest error. A comparison of two spherical averages controls them.

## 1. A weighted inequality on frames

Use normalized measures and real functions throughout. By inner regularity take $`A`$ compact. Set
```math
 D=A\cap(-A),\quad E=S^{d-1}\setminus(A\cup(-A)),\quad
 h=1_D-1_E,\quad w=|h|,\quad \beta=\int h=2\mu(A)-1.
```
We may assume $`\beta>0`$ and $`d`$ sufficiently large. Both functions are even. If $`x\in D`$ and $`y,z`$ are unit vectors with $`y-z=x`$, then
```math
 h(y)+h(z)\le -|w(y)-w(z)|.
 \tag{1}
```
Indeed, if one of $`y,z`$ belongs to $`D`$, the other must belong to $`E`$, by considering both signs of $`x`$. When neither belongs to $`D`$, both scores are zero or negative, which also gives (1).

Let $`(u,v,t)`$ be a uniform orthonormal triple in $`\mathbb R^d`$. Write $`n=d-1`$. For fixed $`u`$, on the unit sphere of $`u^\perp`$ define
```math
 g_u(v)=h((u-v)/\sqrt2),\qquad f_u(v)=|g_u(v)|,\qquad
 a_u=\int g_u,\qquad s_u=\int f_u.
```
Use $`U`$ for the operator on this sphere averaging over vectors perpendicular to its argument. Set
```math
 H(u,v)=(Ug_u)(v),\quad W(u,v)=(Uf_u)(v),\quad
 R(u,v)=H(u,v)/W(u,v),
```
with every zero-denominator quotient in the proof set to zero. In particular $`|R|\le1`$.

When $`x=(u-v)/\sqrt2\in D`$, take $`y=(u-t)/\sqrt2`$ and $`z=(v-t)/\sqrt2`$ in (1). Average in $`t`$ given $`u,v`$ to get
```math
 H(u,v)+H(v,u)\le-|W(u,v)-W(v,u)|.
```
This implies $`R(u,v)+R(v,u)\le0`$. In fact, writing the two denominators as $`b\le c`$, when $`b>0`$ the sum of the ratios is at most
$`-(c-b)/c+b(1/b-1/c)=0`$. When $`b=0`$ the conclusion follows directly.

The indicator of $`x\in D`$ equals $`(f_u(v)+g_u(v))/2`$ and is unchanged by the swap. Thus
```math
 0\ge\mathbb E_{u,v}\big[(f_u(v)+g_u(v))R(u,v)\big].
 \tag{2}
```
Replacing $`R`$ by $`a_u/s_u`$ in this expectation gives
```math
 \beta+B,\qquad B=\mathbb E_u(a_u^2/s_u),
 \tag{3}
```
since $`x`$ is uniform. We estimate the replacement error in terms of $`B`$ itself.

## 2. Spherical averages

On $`S^{k-1}`$ let $`T_{k,r}`$ average at inner product $`r`$. Write $`P_j`$ for orthogonal projection onto the spherical harmonics of degree $`j`$ on the sphere in use. The eigenvalue on this space is
```math
 q_{k,j}(r)=\mathbb E\big(r+i\sqrt{1-r^2}\,V\big)^j,
 \tag{4}
```
where $`V`$ is a coordinate on the uniform $`S^{k-2}`$. The [Taylor argument for (4)](https://github.com/1337isnot1337/solved-conjectures/blob/75b8c909112949db18681ce503f3b73d1a3ee620/research/bukh-zero-sum-sphere/antipodal.md) works for every $`r`$. To recall it, in the average of a homogeneous harmonic polynomial at $`r x+\sqrt{1-r^2}Y`$, the uniform unit vector $`Y\in x^\perp`$ has zero odd moments. Its even differential moments satisfy
```math
 \mathbb E(Y\cdot\nabla)^{2l}
 =\mathbb E V^{2l}\big(\Delta-(x\cdot\nabla)^2\big)^l
```
with $`x`$ fixed in the operators. Harmonicity removes $`\Delta`$, and homogeneity along $`x`$ gives (4). Different degrees are orthogonal by Green's identity on the ball, since the radial derivative on the boundary multiplies each polynomial by its degree. Harmonic decomposition of polynomials and density give the expansion in $`L^2`$. The averaging operators are contractions by Jensen's inequality.

Integration of the coordinate density gives
```math
 \mathbb E V^{2l}=\frac{1\cdot3\cdots(2l-1)}
 {(k-1)(k+1)\cdots(k+2l-3)}.
```
In particular $`U=T_{n,0}`$ kills odd modes, multiplies degree two by $`-1/(n-1)`$ and has absolute eigenvalues at most $`3/((n-1)(n+1))`$ on degrees at least four. Consequently, for any $`F`$ on $`S^{n-1}`$,
```math
 UF=\int F-\frac{P_2 F}{n-1}+J_F,\qquad
 \|J_F\|_2\le C d^{-2}\|F\|_2 .
 \tag{5}
```
Here and below $`C`$ denotes an absolute constant which may increase.

## 3. Transferring degree two to the original sphere

We claim
```math
 \mathbb E_u\|P_2g_u\|_2^2\le C(\log d)^2(B+d^{-10}).
 \tag{6}
```
Take $`L=\log d`$, $`r=1/L`$, $`b=(1+r)/2`$ and $`c=1/\sqrt2`$. If $`v,v'`$ are uniform at inner product $`r`$ in $`u^\perp`$ and $`u`$ is uniform, the vectors $`(u-v)/\sqrt2,(u-v')/\sqrt2`$ are uniform at inner product $`b`$ by rotation invariance. Also $`a_u=(T_{d,c}h)(u)`$. Thus
```math
 \mathbb E_u\langle g_u,T_{n,r}g_u\rangle
  =\langle h,T_{d,b}h\rangle,\qquad
 \|T_{d,c}h\|_2^2\le B .
 \tag{7}
```

For $`k=n,d`$, $`t=r,b,c`$ and $`j\le M=\lceil40L\rceil`$, the binomial expansion in (4) and the moment formula give
```math
 |q_{k,j}(t)/t^j-1|
 \le \exp\left(\frac{j^2}{2(k-1)t^2}\right)-1=o(1)
```
uniformly. For $`j>M`$, the modulus inside the power in (4) is at most one. Bounding it to power $`M`$ and using the same moment formula gives
```math
 |q_{k,j}(t)|\le
 t^M\mathbb E\exp\left(\frac{M V^2}{2t^2}\right)
 \le 2t^M\le 2d^{-10}.
```
Indeed the exponential series after expectation is bounded by the geometric series with ratio $`M/((k-1)t^2)=o(1)`$, using $`(2l-1)!!\le2^l l!`$. For large $`d`$ all three parameters are at most $`c`$.

It follows that the left side of the first equality in (7) is at least
```math
 \tfrac12 r^2\,\mathbb E_u\|P_2g_u\|_2^2-2d^{-10}.
```
For $`j\le M`$, the ratio $`b^j/c^{2j}=(1+r)^j`$ is bounded by an absolute constant. Hence $`q_{d,j}(b)\le C q_{d,j}(c)^2`$ for these degrees. The right side of that equality is therefore at most $`CB+2d^{-10}`$, proving (6).

## 4. The normalization error

For any real degree-two harmonic $`Q`$ on a unit sphere and any $`p\ge2`$,
```math
 \|Q\|_p\le C p\,\|Q\|_2 .
 \tag{8}
```
Here is a short proof. Extend $`Q`$ homogeneously. At a standard Gaussian vector $`G`$ it has the law of $`\sum_i\lambda_i(G_i^2-1)`$ by diagonalization and zero trace. Normalize $`\sum_i\lambda_i^2=1`$ in the nonzero case. For $`|z|\le1/4`$ the logarithm of its moment generating function is
```math
 \sum_i[-z\lambda_i-\tfrac12\log(1-2z\lambda_i)]\le C z^2
```
by the Taylor series. This gives an exponential tail and hence a $`p`$-norm at most $`Cp`$, while the second moment is two. Independence of Gaussian length and direction transfers the bound to the sphere since $`\||G|^2\|_p\ge\||G|^2\|_2`$.

Fix $`u`$ and abbreviate $`f=f_u,g=g_u,a=a_u,s=s_u`$. If $`s\lt d^{-3}`$, then $`\int f|R-a/s|\le2d^{-3}`$. Otherwise apply (8) and Hölder's inequality with $`p=\lceil 3L\rceil`$. Since $`s^{-1/p}\le e`$, we obtain
```math
 \int f|Q|\le C Ls\|Q\|_2,\qquad
 \|P_2 f\|_2\le C Ls.
 \tag{9}
```
The second inequality follows by applying the first to $`Q=P_2 f`$ and using orthogonality.

The set where $`|W-s|>s/2`$ has $`f`$-weighted measure at most $`C d^{-2}`$. To see this, use (5) for $`f`$. By (8) at $`p=4`$ and (9), the probability that $`|P_2 f|>(n-1)s/4`$ is at most $`C L^4/d^4`$. The $`f`$-weighted measure of $`|J_f|>s/4`$ is at most
```math
 \min\{s,Cd^{-4}/s\}\le C d^{-2}.
```
The ratio error on the exceptional set is at most two.

On the rest,
```math
 |R-a/s|\le 2|H-a|/s+2|a|\,|W-s|/s^2 .
```
Integrate against $`f`$ and use (5), (9) and $`\int f|J_g|\le C d^{-2}s`$, the last by Cauchy–Schwarz since $`g^2=f`$. The same residual bound holds for $`J_f`$. With $`\|P_2 f\|_2\le\sqrt s`$ and $`|a|\le s`$, this yields in all cases
```math
 \int f|R-a/s|
 \le C d^{-2}+\frac{C L}{d}\left(\|P_2g\|_2+\frac{|a|}{\sqrt s}\right).
```

Finally, $`0\le f+g\le2f`$. Average in $`u`$, apply Cauchy–Schwarz and (6), and use (2) and (3). We get
```math
 \beta+B\le C d^{-2}+\frac{C L^2}{d}\sqrt B.
```
Completing the square bounds $`\beta`$ by $`C L^4/d^2`$. The constants are independent of the compact set. This proves the theorem. ∎
