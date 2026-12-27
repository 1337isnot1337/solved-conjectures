# Fourier entropy below a cutoff

**Research note, 27 December 2026.** This is a partial estimate for [Friedgut–Kalai, ProofAtlas rank 277](https://www.proofatlas.ai/open-problems/#problem-fourier-entropy-influence-conjecture). The logarithmic factor remains. See the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/2389), [sources](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/SOURCES.md) and [checks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/check.py).

The [selection proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/selection.md) treats arbitrary selections of frequencies and proves a moment estimate. The [limiting exponent](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/endpoint.md) gives the sharp coefficient on the influence ratio. The [positive-part estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/excess.md) improves the two constants in the fair-cube bound (S2) with total influence deficit. [Uyar, Section 7.6](https://doi.org/10.5281/zenodo.25126903) already implies the order of the cutoff estimate below. The comparison is in the [source notes](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/SOURCES.md).

The [adaptive-program note](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/adaptive.md) gives a separate bound in terms of the entropy of the first query in a frequency. It implies logarithmic dependence on the width for adaptive read-once programs with a bounded number of possible query layers per variable.

Let # Fourier entropy below a cutoff

**Research note, 27 December 2026.** This is a partial estimate for [Friedgut–Kalai, ProofAtlas rank 277](https://www.proofatlas.ai/open-problems/#problem-fourier-entropy-influence-conjecture). The logarithmic factor remains. See the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/2389), [sources](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/SOURCES.md) and [checks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/check.py).

The [selection proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/selection.md) treats arbitrary selections of frequencies and proves a moment estimate. The [limiting exponent](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/endpoint.md) gives the sharp coefficient on the influence ratio. The [positive-part estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/excess.md) improves the two constants in the fair-cube bound (S2) with total influence deficit. [Uyar, Section 7.6](https://doi.org/10.5281/zenodo.25126903) already implies the order of the cutoff estimate below. The comparison is in the [source notes](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/SOURCES.md).

f`$ be a nonconstant sign on a finite uniform cube. Write $`\mu(S)=\widehat f(S)^2`$ for its squared Walsh law, $`K=|S|`$ for the sample size, $`I=\mathbb E K`$ for total flip influence and $`M_d=\mathbb E\min(K,d)`$. Use **natural logarithms** throughout, with $`h(u)=u\ln(1/u)`$ and $`h(0)=0`$.

**Cutoff bound.** For every integer $`d\ge1`$,

```math
 \sum_{|S|\le d} h(\mu(S))
 \le \mathrm e M_d\bigl(17+2\ln(d I/M_d)\bigr).
 \tag{1}
```

The sum includes the empty set and uses the original masses. [Kelman, Kindler, Lifshitz, Minzer and Safra, Theorem 1.3](https://arxiv.org/pdf/1911.10579#page=4) bound low-degree entropy by a logarithmically weighted low-degree influence plus a constant times $`I`$. Here large frequencies enter $`M_d`$ at cost $`d`$ per unit mass. The remaining dependence on $`I/M_d`$ is logarithmic. The two bounds weight the spectrum differently.

For example, take majority on $`2m+1`$ bits and $`d=1`$. Each singleton coefficient and each flip influence equal $`b=4^{-m}\binom{2m}{m}`$ by the tie condition. Thus $`M_1=1`$, $`I=(2m+1)b`$ grows as the square root of $`m`$, and the left side equals $`(2m+1)b^2\ln(1/b^2)`$, of order $`\ln m`$. This also shows why a bound in terms of $`M_d`$ and $`d`$ alone would fail. The sharper results known for majority do not require (1).

## A weighted inequality

Write $`W_k=\Pr(K=k)`$, $`H_k=\sum_{|S|=k}h(\mu(S))`$, $`V=1-W_0`$ and $`L_r=\sum_{j=1}^r 1/j`$, with $`L_0=0`$. For $`0\le z\le1`$ define

```math
 \Phi_z=H_0+\sum_{k\ge1}z^{k-1}H_k,\qquad
 B=\sum_{k\ge1}k z^{k-1}W_k,\qquad
 T=\sum_{k\ge1}W_k\sum_{j=0}^{k-1}z^j.
```

Use $`0^0=1`$. We prove

```math
 \Phi_z\le \min\{T,2(I-B)\}+2B\ln(I/B)
 +\frac{45}{4}(T-V)
 +2\sum_{k\ge2} k L_{k-1}z^{k-1}W_k .
 \tag{2}
```

The term involving $`B\ln(I/B)`$ vanishes at $`B=0`$. At $`z=1`$ this gives a harmonic weight and a remainder bounded by $`(45/4)(I-V)`$.

## The effect of fixing one bit

Use the same notation for any sign $`g`$, including constant restrictions. Let $`D_i\Phi_z`$ be its weighted entropy minus the average of the two weighted entropies after fixing bit $`i`$. For a frequency $`A`$ missing $`i`$, put

```math
 a=\widehat g(A),\qquad b=\widehat g(A\cup\{i\}),\qquad
 x=a^2,\qquad y=b^2.
```

The two restricted coefficients are $`a+b`$ and $`a-b`$. Introduce

```math
 E(x,y)=h(x)+h(y)-h(x+y),\qquad
 J(a,b)=h(x+y)-\tfrac12 h((a+b)^2)-\tfrac12 h((a-b)^2).
```

For $`w_{-1}=w_0=1`$ and $`w_k=z^{k-1}`$ for $`k\ge1`$, this pair contributes to $`D_i\Phi_z`$ exactly

```math
 w_{|A|}\bigl(E(x,y)+J(a,b)\bigr)
 +(w_{|A|+1}-w_{|A|})h(y).
 \tag{3}
```

The unweighted decomposition into erasure entropy and a Jensen–Shannon term appears in [González, MacManus and Pereyra](https://arxiv.org/abs/2606.00246) and [Shmalo](https://doi.org/10.5281/zenodo.24125405).

For the erasure terms use the **shifted weights** $`\nu(S)=w_{|S|-1}\mu(S)`$. The function $`E`$ is homogeneous and increasing in each argument, by differentiation in the positive quadrant and continuity at the boundary. Hence $`w_{|A|}E(x,y)\le E(\nu(A),\nu(A\cup\{i\}))`$. With $`m=\sum_S\nu(S)>0`$, the sum over all pairs and all bits on the right is $`m`$ times the sum of the conditional entropies of each bit given all the other bits under $`\nu/m`$. Conditioning only on preceding bits increases this sum to the joint entropy. Nonnegativity of the relative entropy of $`\nu/m`$ against $`\mu`$ then gives

```math
 \sum_{i,A} w_{|A|} E(x,y)
 \le \sum_S \nu(S)\ln\frac m{\nu(S)}
 \le \sum_{k\ge0} w_{k-1} H_k .
```

The zero-mass case is immediate. Adding the last terms of (3) changes the coefficient of $`H_k`$ to $`w_{k-1}+k(w_k-w_{k-1})=w_k-(1-z)w'_k`$. Thus

```math
 \sum_i D_i\Phi_z+(1-z)\partial_z\Phi_z-\Phi_z
 \le \sum_{i,A}w_{|A|}J(a,b).
 \tag{4}
```

The scalar estimate $`J(a,b)\le2\min(a^2,b^2)`$ is the two-point logarithmic Sobolev inequality. To see it directly, divide by the larger square and set $`u`$ equal to the smaller absolute value over the larger. The resulting function is
```math
 (1+u)^2\ln(1+u)+(1-u)^2\ln(1-u)-(1+u^2)\ln(1+u^2).
```
It and its first derivative vanish at zero. Its second derivative on $`[0,1)`$ is
$`4+2\ln((1-u^2)/(1+u^2))-4u^2/(1+u^2)\le4`$. Continuity handles equality of the squares. For nonempty $`A`$, using $`2b^2`$ and summing gives a bound of $`2\sum_{k\ge2}kz^{k-2}W_k`$.

## The pairs at the empty set

Here we need a cost proportional to $`\tau=\sum_{k\ge2}W_k`$, with no degree factor. The following elementary estimate is a form of the degree-one stability argument.

Homogenize the constant and linear part by an extra independent sign $`x_0`$. Specifically, take $`G(x_0,x)=x_0 g(x_0x)`$ and let $`P=\sum_{j\ge0}a_jx_j`$ be its level-one part. The coefficients are the original constant and singleton coefficients. Put $`s=\sum_j a_j^2=1-\tau`$, $`\delta=s-\max_j a_j^2`$ and $`Q=P^2-s`$. Orthogonality gives

```math
 2s\delta\le 2\left(s^2-\sum_j a_j^4\right)=\|Q\|_2^2
 =\langle Q,(P-G)(P+G)\rangle
 \le \sqrt{\tau}\bigl(\|PQ\|_2+\|Q\|_2\bigr).
```

Since $`Q`$ is homogeneous of degree two, $`\|PQ\|_2^2\le5s\|Q\|_2^2`$. Indeed each output triple has three summands, so Cauchy–Schwarz and summation cost at most $`3s\|Q\|_2^2`$. For output singleton $`j`$ the coefficient is $`\sum_{r\ne j}a_r\widehat Q(\{j,r\})`$, giving at most $`2s\|Q\|_2^2`$ after summation. For $`s\ge4/5`$ it follows that $`\delta\le(1/\sqrt s+\sqrt5)^2\tau/2\le45\tau/8`$. For smaller $`s`$, $`\delta\le s\le4\tau`$.

Removing the largest square shows $`\sum_{i\ge1}\min(a_0^2,a_i^2)\le\delta`$, whether the largest is the constant or a singleton. The empty-set pairs in (4) therefore cost at most $`45\tau/4`$.

## Random restrictions

Fix $`0<c\le1`$. Keep each bit live independently with probability $`p\in[c,1]`$ and fix the others to independent fair values. Write $`g_p`$ for the resulting sign. Set
```math
 u(p)=1-c/p,\qquad F(p)=\mathbb E\Phi_{u(p)}(g_p).
```

Differentiating the product distribution, each live bit contributes the difference from fixing it, with multiplier $`1/p`$. Since $`p u'(p)=1-u(p)`$, (4) gives

```math
 \left(\frac{F(p)}p\right)'
 \le \frac1{p^2}\mathbb E\left[
 \frac{45}{4}\tau(g_p)+2\sum_{j\ge2} j u(p)^{j-2} W_j(g_p)\right].
 \tag{5}
```

For a fixed live set, averaging the squared coefficients over the fixed values groups the original masses by their intersection with the live set, by Parseval. Thus the expected level masses are the law of a binomial thinning of $`K`$ with retention $`p`$. Write $`z=1-c`$. For each original size $`k\ge2`$, and $`Y_p`$ binomial with parameters $`k,p`$,

```math
 \begin{aligned}
 \int_c^1\frac{\Pr(Y_p\ge2)}{p^2}\,dp
 &=\sum_{j=1}^{k-1}z^j,
 \\ \int_c^1 \frac{\sum_{j\ge2}j u(p)^{j-2}\Pr(Y_p=j)}{p^2}\,dp
 &=k z^{k-1}L_{k-1}.
 \end{aligned}
```

For the first identity integrate by parts using $`(\Pr(Y_p\ge2))'=k(k-1)p(1-p)^{k-2}`$. The second integrand equals $`k[z^{k-1}-(1-p)^{k-1}]/(p-c)`$. Expand the difference of powers before integrating. Both contributions vanish at sizes zero and one.

It remains to bound $`F(c)/c`$. Only levels zero and one occur there. For any sign $`g`$, let $`p_i`$ be its flip influence and $`a=|\widehat g(\emptyset)|`$. Its singleton coefficients satisfy $`|\widehat g(\{i\})|\le p_i\le1-a`$ by the two-point sign table. Hence $`W_1\le(1-a)I`$ and $`I-W_1\ge a I\ge a(1-a^2)`$. Therefore
```math
 H_0\le \min\{V,2(I-W_1)\},\qquad
 H_1\le 2 W_1\ln(I/W_1).
```

For the first inequality use $`h(a^2)\le1-a^2`$ and $`h(a^2)\le2a(1-a)`$. For the second apply Jensen to the logarithm with weights proportional to the singleton squares and use $`\sum_i|\widehat g(\{i\})|\le I`$. The zero cases follow by continuity. At parameter $`c`$, the expected values of $`V,W_1,I`$ are $`cT,cB,cI`$, respectively. The two bounds are concave in the displayed statistics, so averaging and dividing by $`c`$ gives the first two terms of (2). Integrating (5) proves (2) for $`z\lt1`$. Continuity gives $`z=1`$.

## Passing to the cutoff

Choose $`z=1-1/d`$. For $`1\le k\le d`$ we have $`z^{k-1}\ge1/\mathrm e`$, also for $`d=1`$ under the power convention above. Put $`M=M_d`$. Then $`B\le T\le M\le I`$. Also
```math
 \sum_{k\ge1} k^2z^{k-1}W_k\le (4/\mathrm e)d M.
```

For $`k\le d`$ use $`k^2\le dk`$. For $`k>d`$ put $`y=k/d`$ and use $`y^2\exp(1-y)\le4/\mathrm e`$. Since $`L_{k-1}\le1+\ln k`$, Jensen gives
```math
 \sum_{k\ge2} k L_{k-1}z^{k-1}W_k
 \le B\left(1+\ln\frac{4dM}{\mathrm e B}\right).
```

Use this in (2), bounding $`B\ln(M/B)\le M/\mathrm e`$. The result is
```math
 \Phi_z\le M\left(\frac{49}4+2\ln 4+\frac4{\mathrm e}+2\ln\frac{d I}{M}\right).
```
The first three terms in parentheses sum to less than 17, proving (1).

The long-range loss in (2) is the integral of the nonempty pairs in (5). An argument bounding that integral after the erasure deficit in (4) is restored, uniformly by a constant times $`I`$ at $`z=1`$, would imply the full conjecture.
