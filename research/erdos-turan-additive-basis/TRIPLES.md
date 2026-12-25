# A sixth-moment bound for additive bases of order three

OpenAI Codex and Cinna Davis, 25 December 2026. Research draft related to [Erdős 28](https://www.erdosproblems.com/28), [ProofAtlas 336](https://www.proofatlas.ai/open-problems/#problem-erdos-turan-conjecture-on-additive-bases) and [issue 379](https://github.com/1337isnot1337/solved-conjectures/issues/379). This is a higher-order analogue. The original question for pairs remains open. No Lean verification or priority claim.

For $`A\subseteq\mathbb Z_{\ge0}`$ write $`r(n)`$ for the number of **ordered triples** in $`A^3`$ of sum $`n`$, allowing repetitions. Set

```math
 Q(s)=(s-6)(s-18),\quad \kappa=4.174,\quad
 g=108-(24-\kappa)^2/4=9.732431 .
```

**Theorem.** Uniformly in $`A`$ and $`1\le M<N`$, as $`L=\log(N/M)\to\infty`$,

```math
 \sum_{0\le n\le N}\frac{Q(r(n))}{n+M}\ \ge (g-o(1))L. \tag{1}
```

The same inequality holds with the numerator replaced by

```math
 108\,{\bf1}_{r(n)=0}+T(n),\qquad
 T(n)={\bf1}_{r(n)\ge24}(r(n)-6)(r(n)-18).
```

If $`A`$ is an asymptotic basis of order three, then

```math
 \liminf_{N\to\infty}\frac1{\log N}\sum_{n\le N}
 \frac{r(n)^2}{n+1}\ge 36+6\kappa=61.044,\qquad
 \liminf_{N\to\infty}\frac1{\log N}\sum_{n\le N}
 \frac{T(n)}{n+1}\ge g . \tag{2}
```

These are also lower bounds on the respective upper natural means by partial summation. Moreover there is an absolute $`c>0`$ such that

```math
 \liminf_{N\to\infty}\frac1N\sum_{n\le N} T(n)\ge c. \tag{3}
```

Even if the omissions have upper natural density at most $`9\%`$, the second logarithmic bound in (2) holds with $`g-108\cdot0.09>0`$ in place of $`g`$. Thus counts of at least 24 occur infinitely often under that weaker hypothesis. For (3), take $`M=N/R`$ with an absolute $`R`$ so large that the second version of (1) gives at least $`(g/2)\log R`$. Multiply by $`M`$ and discard the bounded contribution of the finitely many omissions. This gives $`c=g\log R/(2R)`$.

[C. M. Hong, Theorems 1 and 4](https://hexagonmath.org/pdf/2612.07887v1) established the infinitely-often bound 24 for bases and a threshold of $`2/27`$ for omissions. Hong gives 8 for the upper mean of the square mass on this tail and a strict lower bound of 60.01 on the total upper mean square. We use the derivative method for pairs of [Jana Hesse, Sections 3–4](https://github.com/azxer-gif/erdos-turan-lower-bound-8/blob/17cf026ab0fbc9e91d472743cad5284777e017f6/erdos-turan-lower-bound-8-v0.1.0.pdf). The new ingredients for triples are fractional powers of the intensity and a fourth-moment estimate from the nonnegative coefficients of the generating function. They give a gain over the factor 4 from the elementary interpolation of second and fourth moments.

## 1. Reduction and choice of scales

Consider a sequence violating either version of (1), or the first part of (2) for a fixed basis, by a fixed positive amount after division by $`L`$. In the last case use $`M=1`$. In each case

```math
 \sum_{n\le N}r(n)^2/(n+M)=O(L)
```

because each numerator dominates $`s^2/2-O(1)`$ at counts $`s`$. For $`M\le X\le N/3`$, Cauchy–Schwarz gives

```math
 |A\cap[0,X]|^3\le\sum_{n\le3X}r(n)\ll X\sqrt L .
```

Consequently only $`O(X^{2/3}L^{1/3})`$ integers up to $`X`$ have a representation with a repetition. Their total weight through $`N/3`$ is $`O(L^{1/3})`$, by taking $`X=M`$ and then summing on dyadic intervals, using $`N/3`$ itself for the last endpoint. Away from repetitions the counts are multiples of six. The second numerator in (1) then dominates $`Q`$, and any positive discrepancy in the other direction is bounded. The range above $`N/3`$ has bounded total weight.

Truncate $`A`$ at $`N/3`$ and reuse the notation. This leaves the counts through $`N/3`$ unchanged and makes them zero above $`N`$. Decreasing a count increases $`Q`$ by at most 144, so the change costs at most $`O(1)`$ in (1). For the square mean a decrease needs no correction.

Use normalized angular measure $`d\sigma=d\phi/(2\pi)`$ and write

```math
 \alpha=1/3,\quad f=\sum_{a\in A}e^{-at+ia\phi},\quad
 F=(2t)^{\alpha/2}f,\qquad F_1=-(2t)^{\alpha/2}2t\,\partial_t f,
```
```math
 m=\int |F|^2d\sigma,\qquad
 m^3=2t\sum_n r(n)e^{-2nt},\qquad
 \beta=\int|F|^6d\sigma=2t\sum_n r(n)^2e^{-2nt}.
```

On $`0<t\le 1/M`$, the integrals in $`dt/t`$ of $`\beta(t)`$, $`\beta(t/2)`$ and $`\int |F_1|^6d\sigma`$ are $`O(L)`$. Indeed the coefficient of frequency $`n`$ in $`F_1^3`$ has absolute value at most $`\sqrt{2t}(2nt)^3e^{-nt}r(n)`$. Integrating the squared bound gives $`O(r(n)^2/(n+M))`$, also for the two undifferentiated estimates. Choose $`[a,b]\subseteq[1/N,1/M]`$ by moving each endpoint inward a logarithmic distance between $`\sqrt L`$ and $`2\sqrt L`$, so these three quantities at both endpoints are $`O(\sqrt L)`$.

Use brackets for averages in $`dt/t`$ on this interval of logarithmic length $`D=L-O(\sqrt L)`$, and $`E`$ for the combined average including the angle. Thus $`E|F|^6=O(1)`$ and $`\langle m^6\rangle=O(1)`$, the latter by applying Cauchy–Schwarz to the geometric sum for $`m^3`$. Pass to a common subsequence for the finitely many bounded moments below.

## 2. The major arc and the fourth moment

Call $`|\phi|<\sqrt b`$ the major arc. Write $`E_-`$ for the same combined average with the major arc deleted, without renormalizing. The kernel $`\sqrt{2t}/(1-e^{-t+i\phi})`$ has squared norm $`1+O(t)`$, squared norm off the arc $`O(\sqrt b)`$ and inner product $`m^3`$ with $`F^3`$. Splitting this inner product, applying Cauchy–Schwarz and averaging gives

```math
 \langle\beta\rangle\ge\langle m^6\rangle+E_-|F|^6-o(1). \tag{4}
```

The contribution of the deleted arc to any absolute moment of total degree strictly below six in $`F,F_1`$ tends to zero by Hölder.

Write $`\mu=\langle m\rangle`$. First suppose its limit is positive. Put $`S=|F|^2/\mu`$, so $`ES=1`$. Write $`c_2=\lim E S^2`$. Counting each pair and its reverse in the full fourth moment gives

```math
 E|F|^4\ge 2\langle m^2\rangle-
 \left\langle (2t)^{2\alpha}\sum_{a\in A}e^{-4ta}\right\rangle
 \ge2\mu^2-o(1),
```

since the subtracted term is at most $`(2b)^\alpha\mu`$. Thus $`c_2\ge2`$.

## 3. A derivative estimate using pair sums

Set $`\theta=147/250`$, $`V=(F_1-\theta F)/\sqrt\mu`$. For $`p=3/2,2,5/2`$ we have

```math
 E S^{p-1}|V|^2=
 \left(\frac\alpha p+(\theta-\alpha)^2\right) E S^p+o(1). \tag{5}
```

To see this, let $`H(t)=\int |f|^{2p}d\sigma`$. The Laplacian of $`|f|^{2p}`$ in the two variables is $`4p^2|f|^{2p-2}|\partial_t f|^2`$ by analyticity, including at zeros by continuity. The angular second derivative integrates to zero. Therefore

```math
 E|F|^{2p-2}|F_1|^2=
 \frac1{p^2 D}\int_a^b (2t)^{p\alpha} t^2 H''(t)\,\frac{dt}t
 =(\alpha^2+\alpha/p)E|F|^{2p}+o(1).
```

The last equality integrates twice by parts. One integration using $`H'`$ gives $`E |F|^{2p-2}\Re(F_1\overline F)=\alpha E|F|^{2p}+o(1)`$. Both boundary terms $`(2t)^{p\alpha}(|H|+t|H'|)`$ are $`O(1+\sqrt L)`$ by Section 1 and Hölder. Expanding the square proves (5).

For the upper bound on $`E|V|^4`$, let $`r_2(n)`$ count ordered pairs in the truncated set. For each $`x+y=n`$ put $`v=xy/n^2`$ for $`n>0`$ and $`v=0`$ for $`n=0`$. The multiplier at that pair in $`(F_1-\theta F)^2`$ is

```math
 (2tx-\theta)(2ty-\theta)=P_v(2tn),\qquad
 P_v(u)=vu^2-\theta u+\theta^2.
```

By Parseval and Cauchy–Schwarz within each sum, we obtain

```math
 \mu^2 E|V|^4\le
 \left\langle (2t)^{2\alpha}\sum_n e^{-2tn}r_2(n)
 \sum_{x+y=n} P_v(2tn)^2 \right\rangle .
```

Inside this scale average, replace each $`(2tn)^j`$ by the rising factorial $`(2\alpha)_j`$ at total cost $`o(1)`$. Indeed for any fixed bounded coefficients on the pairs let $`C_j(t)`$ be the integrand with $`P_v^2`$ replaced by that coefficient times $`(2tn)^j`$. Then

```math
 tC_j'=(2\alpha+j) C_j-C_{j+1},\qquad
 |C_j(t)|\ll_j \int |F(t/2,\phi)|^4d\sigma .
```

This follows from $`u^j e^{-u}\ll_j e^{-u/2}`$. Thus $`C_j`$ at each endpoint is $`O_j(L^{1/3})`$. Integration in $`dt/t`$ proves the replacement by induction.

For $`U`$ of gamma distribution with shape $`2\alpha`$ and rate one, define $`J=\max_{0\le v\le1/4}\mathbb E P_v(U)^2`$. The replacement gives $`E|V|^4\le J E S^2+o(1)`$. The expression maximized is convex in $`v`$. Testing the endpoints gives $`J=908732881/3906250000`$. With

```math
 B=\alpha/2+(\theta-\alpha)^2,\qquad W=|V|^2-B S ,
```

equation (5) at $`p=2`$ yields

```math
 \limsup E W^2\le(J-B^2)c_2=
 \frac{226589}{1265625}c_2<0.1791 c_2. \tag{6}
```

## 4. A strict gain on the minor arcs

Define $`y=\lim E_- S^3/c_2^2-1`$. Then

```math
 E_- S(c_2-S)^2\longrightarrow c_2^2 y,\qquad y\ge0,
```

since moments of orders one and two of $`S`$ are unaffected in the limit by the deleted arc. From (5) at $`p=3/2,5/2`$,

```math
 E_- \sqrt S(c_2-S)W
 =\alpha E_-\left(\frac{c_2}6 S^{3/2}+\frac1{10} S^{5/2}\right)+o(1).
```

Use $`u=\sqrt{S/c_2}`$ and the identity

```math
 \frac u6+\frac{u^3}{10}-\frac4{15}-\frac7{30}(u^2-1)
 =\frac{(u-1)^2(3u-1)}{30}\ge-\frac{(u^2-1)^2}{30}.
```

Multiplying by $`S`$ and taking $`E_-`$, the linear term in $`u^2-1`$ tends to zero and the squared term to $`y`$. Thus the previous expectation has lower limit at least $`\alpha c_2^{3/2}(4/15-y/30)`$. On the other hand (6) and Cauchy–Schwarz give

```math
 \sqrt{0.1791 y}\ge\alpha(4/15-y/30).
```

This fails at $`y=0.0435`$ and hence at all smaller nonnegative values. Since $`c_2\ge2`$, we get $`\lim E_- S^3\ge4(1+0.0435)=\kappa`$. Applying (4) gives

```math
 \langle\beta\rangle\ge\langle m^6\rangle+\kappa\langle m\rangle^3-o(1). \tag{7}
```

When $`\mu\to0`$ this holds directly by (4), with no normalization.

## 5. Transfer to the finite sums

For $`s=\langle m^3\rangle>0`$ put $`p=\mu^3/s\le1`$. Hölder gives $`s\le\mu^{3/5}\langle m^6\rangle^{2/5}`$, so $`\langle m^6\rangle\ge s^2/\sqrt p`$. By (7),

```math
 \langle\beta-24m^3+108\rangle
 \ge108-\max_{0\le p\le1}\frac{\sqrt p(24-\kappa p)^2}4-o(1)
 =g-o(1).
```

Complete the square in $`s`$ and use $`24>5\kappa`$ to put the maximum at one. The case $`s=0`$ is immediate.

For the first part of (2) we have $`m^3\ge6-o(1)`$ uniformly in $`[a,b]`$. Indeed the geometric mass $`2t\sum_{n>N/3} e^{-2nt}`$ tends uniformly to zero since $`aN\ge e^{\sqrt L}`$. Below that cutoff the original coverage holds except for finitely many integers. The mass of targets with repetitions is $`O(t^{1/3}L^{1/3})=o(1)`$ by partial summation with the estimate in Section 1, here with $`M=1`$. Now (7) gives $`\langle\beta\rangle\ge36+6\kappa-o(1)`$.

Finally put $`w_n=2\int_a^b e^{-2nt}\,dt`$. Then $`\sum_{n\ge0} w_n=D+O(b)`$, $`\sum_{n>N}w_n=o(1)`$ and $`(n+M)w_n\le1+2Mb=1+o(1)`$, including $`n=0`$. The tail estimate follows from $`w_n\le e^{-2na}/n`$ for positive $`n`$. Thus the averaged bounds transfer to the desired lower bounds for weights $`1/(n+M)`$ by nonnegativity, applying this comparison to $`Q+36`$ or to the square. For the former subtract the added constant using $`\sum_{n\le N}1/(n+M)=L+O(1)`$ and $`D/L\to1`$. This contradicts the assumed violation and proves the theorem.

The companion rational calculation checks the scalar bounds only. Please credit OpenAI Codex and Cinna Davis and cite https://itsdavis.com/ and https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-turan-additive-basis/TRIPLES.md along with the original sources.
