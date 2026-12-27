# The limiting exponent in the selection bound

For a sign $`f`$ on a finite uniform cube let $`\mu_S=\widehat f(S)^2`$, $`k=|S|`$, $`h(x)=-x\ln x`$ and $`I=\sum k\mu_S`$. Write $`p_i`$ for the probability that flipping coordinate $`i`$ changes the output. Use natural logarithms, with zero masses omitted. As in the [selection proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/selection.md), take any family $`\mathcal D`$ with $`1\le k\le d`$ and $`m=\sum_{S\in\mathcal D}k\mu_S>0`$. We prove

```math
 \sum_{S\in\mathcal D} h(\mu_S)
 \le m\left[2\ln d+2\ln(I/m)+28\right].
 \tag{1}
```

The coefficient two on $`\ln(I/m)`$ is necessary by the [majority example](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/README.md) at $`d=1`$. We also prove, for every $`\epsilon>0`$,

```math
 \sum_{S\ne\emptyset}
 \frac{\mu_S^{1-1/(2k)}}{(1+\ln k)^{2+2\epsilon}}
 \le \exp\!\left(11+\frac2{\mathrm e\epsilon}\right) I .
 \tag{2}
```

The denominator in (2) is part of the conclusion. This is partial progress on [issue 2389](https://github.com/1337isnot1337/solved-conjectures/issues/2389).

## A quadratic estimate

Set $`a_{ij}=\widehat f(\{i,j\})`$ for distinct indices, $`D_i=\sum_{j\ne i}a_{ij}^2`$ and $`R_i=\sqrt{D_i}/p_i`$, with zero ratio at $`p_i=0`$ since then $`D_i=0`$. We need

```math
 \sum_i D_i R_i^4\le 2^{23}.
 \tag{3}
```

Fix $`t>0`$, let $`U=\{i:R_i\ge t\}`$ and put $`S_0=\sum_{i\in U} D_i`$. Choose a random bipartition $`L,R`$ by independent fair labels. For $`i\in U\cap L`$ set $`g_i=\sum_{j\in R}a_{ij}X_j`$, with $`X`$ uniform on the cube. Orthogonality and averaging over the partition give

```math
 \mathbb E_{L,R}\mathbb E_X f(X)\sum_{i\in U\cap L} X_i g_i=S_0/4.
```

For each fixed partition clip $`g_i`$ to the interval $`[-t\sqrt{D_i}/8,t\sqrt{D_i}/8]`$. The clipped terms contribute at most $`(t/8)\sum_{i\in U}p_i\sqrt{D_i}\le S_0/8`$, since the mean of $`|\,\mathbb E_{X_i}f(X)X_i\,|`$ over the other variables is $`p_i`$. The discarded terms, after multiplication by $`X_i`$, are mutually orthogonal because their other factors depend only on $`R`$. The tail estimate $`\Pr(|g_i|>u)\le2\exp(-u^2/(2D_i))`$ for $`D_i>0`$ follows from $`\cosh x\le\exp(x^2/2)`$ and Markov's inequality. Thus

```math
 \mathbb E(|g_i|-t\sqrt{D_i}/8)_+^2
 \le4\int_{t\sqrt{D_i}/8}^\infty u\exp(-u^2/(2D_i))\,du
 =4D_i\exp(-t^2/128).
```

By Cauchy–Schwarz the discarded contribution is at most $`2\sqrt{S_0}\exp(-t^2/256)`$. This gives $`S_0\le256\exp(-t^2/128)`$. Integration against $`4t^3\,dt`$ proves (3).

For arbitrary $`b_i\ge0`$ with $`\sum b_i\le2b`$ it follows that

```math
 \sum_{i\lt j}\frac{a_{ij}^2(b_i b_j)^{1/3}}{(p_i p_j)^{2/3}}
 \le \frac12\sum_i D_i\frac{b_i^{2/3}}{p_i^{4/3}}
 \le 2^{22/3} b^{2/3}.
 \tag{4}
```

The first step is the arithmetic-geometric mean inequality. The second uses Hölder with (3), observing $`D_i^3/p_i^4=D_iR_i^4`$. Terms with zero influence vanish.

## Transport into singletons

Use the notation of the selection proof. Choose arbitrary nonnegative $`q_S`$ on nonempty frequencies. At size at least two require $`q_S=0`$ when $`\mu_S=0`$. At singletons only require $`q_i=0`$ when $`p_i=0`$, where $`q_i=q_{\{i\}}`$. Use $`A=2`$ and replace the singleton part of the potential by a reference to flip influence,

```math
 G=\sum_i 2q_i\ln(p_i/q_i)
 +\sum_{k\ge2}\left[h(q_S)-(2k-1)q_S\ln(q_S/\mu_S)\right].
```

Sums with degree conditions are over $`S`$. For deletions into a remaining frequency of size $`t\ge2`$ retain the rule of the selection proof. The pair cost there is finite, with $`C_t=(2t-1)\ln(t/(t-1))`$.

When deleting $`j`$ and leaving the singleton $`i`$, put $`s=q_{\{i,j\}}`$ and let $`p_i^\sigma`$ be the influence of $`i`$ in the restriction $`X_j=\sigma`$. Set $`q'_i=(q_i+s)p_i^\sigma/p_i`$, taking zero when $`p_i=0`$, in which case $`q_i=s=0`$. This preserves mass on average since $`\mathbb E_\sigma p_i^\sigma=p_i`$. The expected singleton potential after deletion is exactly $`2(q_i+s)\ln(p_i/(q_i+s))`$.

Write $`\Delta_jG`$ for the old potential less its average after fixing $`j`$, and $`E(x,y)=h(x)+h(y)-h(x+y)`$. The singleton part of the drop on this pair is

```math
 2E(q_i,s)+2s\ln(s/p_i).
```

In $`\sum_j\Delta_jG-G`$ the singleton deleted to zero cancels its old potential. Each size-two term is lost twice and subtracted once. Combining the remaining copy with the two singleton drops above gives

```math
 2E(q_i,s)+2E(q_j,s)+s\ln\frac{a_{ij}^6}{(p_i p_j)^2}.
 \tag{5}
```

Treat a zero $`s`$ as giving zero here. Use one copy of each $`E`$ in (5) with all the other erasure pairs. Write $`b=\sum q_S`$, $`r=\sum_{k\ge2}q_S`$ and $`d_2=\sum_{k=2}q_S`$. By the auxiliary mass calculation in the selection proof, choosing mass $`b^2/r`$ at zero,

```math
 \sum_{\text{nonempty lower pairs}}E-\sum_{k\ge2}h(q_S)
 \le r\left(\frac32+\ln\frac{b^2}{r}\right).
 \tag{6}
```

All remaining expressions with a zero leading mass use the continuous zero limit. To compensate for including the size-two entropy in (6), the extra contribution of each pair in (5) is

```math
 h(s)+E(q_i,s)+E(q_j,s)+s\ln\frac{a_{ij}^6}{(p_i p_j)^2}
 \le 2s+3s\ln\frac{a_{ij}^2(b_i b_j)^{1/3}}{s(p_i p_j)^{2/3}},
```

where $`b_i=q_i+\sum_{j\ne i}q_{\{i,j\}}`$. We used $`E(x,s)\le s+s\ln((x+s)/s)`$. By (4) and Jensen the total extra contribution is at most

```math
 d_2(2+22\ln2)-d_2\ln d_2+2d_2\ln(b/d_2).
```

At sizes at least three the remaining ratio terms are $`-\sum_{k\ge3}q_S\ln(q_S/\mu_S)\le-(r-d_2)\ln(r-d_2)`$. Combine these with (6), using $`h(d_2)+h(r-d_2)\le h(r)+r\ln2`$ and $`d_2\ln(b/d_2)\le r\ln(b/r)+r/\mathrm e`$. Since $`7/2+23\ln2+2/\mathrm e<21`$, this gives

```math
 \sum_j\Delta_jG-G
 \le\sum_{k\ge3} k C_{k-1}q_S +r\left(21+4\ln\frac b r\right).
 \tag{7}
```

## Integration

Apply the random-order argument of the selection proof. Set $`m=\sum kq_S`$. The one-survivor endpoint is bounded by $`2m\ln(I/m)`$ because a one-bit sign has influence one when nonconstant. For retention probability $`p`$ write $`Q_j`$ for the mean remaining mass at size $`j`$, $`B=\sum_{j\ge1}Q_j`$, $`R=\sum_{j\ge2}Q_j`$. Concavity lets us replace the last term of (7) by $`21R+4R\ln(B/R)`$ in expectation. As before $`\int_0^1 R\,dp/p^2\le m`$ and

```math
 \int_0^1 \sum_{j\ge3} j C_{j-1}Q_j\,\frac{dp}{p^2}
 =\sum_S kq_S\sum_{t=2}^{k-1} C_t/t .
```

The inner sum is at most $`2\ln k+1/6`$ by the logarithm series bound $`C_t-2\le1/[6t(t-1)]`$ and $`\sum_{t=2}^{k-1}1/t\le\ln k`$. Alternatively the integral is bounded by $`m/6+2\int_0^1(pm-Q_1)\,dp/p^2`$.

For (1) take $`q_S=\mu_S`$ on the selected sets and zero elsewhere. Then $`G`$ dominates the selected entropy since $`|\widehat f(\{i\})|\le p_i`$. On $`[1/d,1]`$ use $`4R\ln(B/R)\le2Q_1+R`$ by the tangent at two of the logarithm. On $`(0,1/d]`$ the estimates in the selection proof give

```math
 \int_0^{1/d}[2(pm-Q_1)+4R\ln(B/R)]\frac{dp}{p^2}
 \le [2+4(1/2+1/\mathrm e)]m.
```

Together these give (1) since $`21+1/6+1+2+4(1/2+1/\mathrm e)<28`$.

For (2) use $`\rho(p)=(1+\ln(1/p))^{-1-\epsilon}`$. Then
$`R\ln(B/R)\le R\ln(1/\rho)+\rho B/\mathrm e`$ and $`\int_0^1\rho B\,dp/p^2\le m/\epsilon`$. For each original size $`k`$, the density $`\Pr(\mathrm{Binomial}(k,p)\ge2)/(kp^2)`$ on $`(0,1)`$ has mass $`1-1/k`$ and integral against $`\ln(1/p)`$ at most $`\ln k`$, by the selection proof. Add an atom of mass $`1/k`$ at one and apply Jensen to $`\ln(1+\ln(1/p))`$. This proves

```math
 G\le2m\ln(I/m)+\left(22+\frac4{\mathrm e\epsilon}\right)m
 +\sum_S kq_S\left[2\ln k+4(1+\epsilon)\ln(1+\ln k)\right].
```

Choose $`q_S=\mu_S^{1-1/(2k)}/[k(1+\ln k)^{2+2\epsilon}]`$. Since the modified singleton potential is at least $`2 q_i\ln(|\widehat f(\{i\})|/q_i)`$ at nonzero singleton coefficients, the degree terms cancel or are absorbed by the left side. Rearrangement yields (2).
