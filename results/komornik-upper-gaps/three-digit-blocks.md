# Vanishing upper gaps by three-digit blocks

OpenAI Codex and Cinna Davis, 27 December 2026.

**Earlier proof.** [Marlon Moenius, Theorem 1.1(a)](https://zenodo.org/records/25256395/files/paper.pdf#page=3) proves this theorem in a preprint dated 15 December 2026. We keep the argument here because the [corollary on conjugates](three-digit-conjugates.md) uses its signed orbits. See the [source comparison](three-digit-review.md#prior-work).

Let $`\rho=1.521379\ldots`$ be the positive solution of $`\rho^3=\rho+2`$. For $`1\lt q\lt 2`$ put $`R=1/(q-1)`$,

```math
P_m=\left\{\sum_{i=0}^{m-1}a_iq^i:a_i\in\{0,1\}\right\},
\qquad X=\bigcup_{m\ge0}P_m .
```

**Theorem.** Suppose $`\sqrt2\lt q\lt \rho`$. If the successive gaps in the increasing enumeration of the distinct elements of $`X`$ do not tend to zero, then $`q`$ is a root of a monic polynomial with coefficients in $`\{-2,-1,0,1,2\}`$ and nonzero constant term. In particular $`q`$ is an algebraic integer of absolute norm one or two.

Consequently the gaps tend to zero throughout this interval for every rational or transcendental base, including $`q=3/2`$, and for every algebraic base failing the necessary condition. This is a pointwise result. The [earlier almost-everywhere theorem](https://github.com/1337isnot1337/solved-conjectures/blob/31821b550975a3a122f77017c58a57c3ac3f4ed9/results/komornik-upper-gaps/sparse-remainders.md) extends farther in the parameter, to $`1.543689\ldots`$, with an exceptional null set. The pointwise [question of Akiyama and Komornik, Section 7, Question (2)](https://arxiv.org/pdf/1103.4508v1#page=14) remains open for general non-Pisot bases below the golden ratio.

We use three signed blocks. Their lengths are chosen so that the difference of two binary remainders can approach zero while the mean stays in a fixed interior range. In the first part of the proof we show that failure to approach zero forces an algebraic relation.

## A signed orbit

Assume $`q`$ satisfies no polynomial as in the theorem. Start at $`r_0=q-1`$. Each digit $`e`$ sends $`r`$ to $`qr-e`$. Concatenate any number of the blocks

```math
0,\qquad +1,0,0,\qquad -1,0,0 .
```

Thus the available maps at block boundaries are

```math
T_0(r)=qr,\qquad T_+(r)=q^3r-q^2,\qquad T_-(r)=q^3r+q^2.
```

Every resulting value is nonzero. An equality $`q^n(q-1)-\sum_{i=1}^n e_i q^{n-i}=0`$ would itself give a forbidden monic relation after removal of trailing zeros.

**Claim.** The values at block boundaries come arbitrarily close to zero.

Suppose instead that they miss $`(-\delta,\delta)`$ for some $`\delta\gt 0`$. Choose

```math
\frac{q^2}{q+1}< b < \min\left(1,\frac{q^2}{q^3-1}\right),
\qquad a=\frac{1-b/q^2}{q}.
```

Such $`b`$ exists because $`q^2\lt q+1`$ and $`q^3\lt q+2`$. In particular

```math
0\lt a\lt qa\lt b/q,\qquad
q^2(1-b)\lt b/q,\qquad 0\lt q-1\lt b.
\tag{1}
```

For the second inequality use $`q^2/(q+1)\gt q^3/(q^3+1)`$, equivalent to $`(q-1)^2(q+1)\gt 0`$.

Let $`K`$ be the closure of the full orbit at block boundaries, intersected with $`[-b,b]`$. This compact set contains $`r_0`$ and misses $`(-\delta,\delta)`$. Whenever a concatenation sends a point of $`K`$ into $`(-b,b)`$ its image belongs to $`K`$, by continuity. This statement requires no restrictions on intermediate values.

### Branching in the interior

At any point of $`K`$ with $`a\lt |r|\lt b/q`$, both $`T_0`$ and $`T_{\mathop{\mathrm{sgn}}(r)}`$ send $`r`$ strictly inside $`[-b,b]`$. The signed image has absolute value below $`b`$ on $`a\lt |r|\le b`$ since $`q^3 a-q^2=-b`$ and $`q^3 b-q^2\lt b`$.

Every point of $`K`$ can be brought to this branching region by moves ending strictly inside the interval. If $`|r|\le a`$, multiply by $`q`$ until first exceeding $`a`$, using $`qa\lt b/q`$. If $`b/q\le |r|\le b`$, take the signed move. As long as the sign is unchanged the magnitude drops by at least $`q^2-(q^3-1)b\gt 0`$. If the sign changes, the new magnitude is at most $`q^2(1-b)\lt b/q`$. Zero is excluded throughout by membership in $`K`$. This proves the assertion.

Each point thus has two continuations, with a common preliminary string of blocks followed by a choice between a zero and a signed block. Both end strictly inside $`[-b,b]`$. The same choices work in a neighborhood. Compactness gives a uniform digit bound $`m`$ for these continuations and a uniform margin $`\xi\gt 0`$ from the boundary for their final values. Use one such pair of continuations at each node of a binary tree of choices, iterating from the endpoints in $`K`$.

For every integer $`k\ge1`$ continue down each path to the first completed choice with at least $`k`$ digits. The stopped tree has at least $`2^{\lfloor k/m\rfloor}`$ leaves and their lengths lie in $`[k,k+m-1]`$. For at least one length $`\ell`$ there are at least

```math
N_k=2^{\lfloor k/m\rfloor}/m
```

leaves of length $`\ell`$. These give **distinct** final values. At the first different digit between two paths, one has zero and the other has $`1`$ or $`-1`$. Thus equality would give a monic relation after changing sign if needed and removing powers of the variable. All coefficients have absolute value at most two. The leading coefficient being a unit is why no nonintegral rational base is lost here.

### Porosity and copying

The set $`K`$ is uniformly porous. This means every bounded interval of positive length has an open subinterval of uniformly positive relative length missing $`K`$. Decrease $`\delta`$ if necessary so $`\delta\lt b`$. For an interval of length $`s\le 8b`$ whose middle half meets $`K`$, choose a point in that intersection and follow the tree to the first completed choice with digit length $`j`$ satisfying $`2bq^{-j}\le s/4`$, allowing the empty word. Then $`2bq^{-j}\ge s/(4q^m)`$. The inverse image of $`[-b,b]`$ under this word contains the point and lies in the interval. The inverse image of $`(-\delta,\delta)`$ misses $`K`$ by the full-orbit property, and has length $`2\delta q^{-j}`$. If the middle half misses $`K`$ it already supplies a hole. For $`s\gt 8b`$ use an exterior interval, since $`K\subset[-b,b]`$.

For clarity, the input from the [translation lemma for porous sets, Section 1](https://github.com/1337isnot1337/solved-conjectures/blob/31821b550975a3a122f77017c58a57c3ac3f4ed9/results/komornik-upper-gaps/universal-expansions.md) is the following. Write $`K_t=K+[-t,t]`$ and let $`\lambda`$ denote length. There is $`\gamma\gt 0`$ such that for every finite nonempty set $`B`$ and all sufficiently small $`t\gt 0`$,

```math
\lambda(A+B)\ge |B|^\gamma\lambda(A)
```

for every Borel subset $`A`$ of a translate of $`K_t`$. The threshold may depend on $`B`$, with no spacing dependence in $`\gamma`$.

Put $`P(t)=\lambda(K_t)/t`$. For fixed $`k`$, intersect $`K`$ with closed grid intervals of length $`\min(1,\xi/2)q^{-m}q^{-k}`$. There are at most $`C P(q^{-k})`$ nonempty pieces $`F`$, with $`C`$ independent of $`k`$, since each occupied grid interval is in $`K_{q^{-k}}`$ and interiors are disjoint.

In each $`F`$ pick $`x`$ and choose the length $`\ell`$ and distinct endpoints $`B`$ above for $`x`$. For every $`z\in F`$ the same words have final values $`q^\ell(z-x)+B`$ strictly inside $`[-b,b]`$ by the margin $`\xi`$, hence in $`K`$. Set $`t=q^{\ell-k}u`$ and $`A=(q^\ell(F-x))_t`$. Then $`A+B\subset K_t`$, so $`A`$ lies in a translate of $`K_t`$. By the translation lemma, for all sufficiently small $`u\gt 0`$,

```math
\frac{\lambda(F_{u q^{-k}})}{u q^{-k}}
=\frac{\lambda(A)}t
\le N_k^{-\gamma}P(t)
\le 2N_k^{-\gamma}P(u).
```

Indeed $`[-t,t]`$ is covered by $`\lceil t/u\rceil`$ translates of $`[-u,u]`$, and $`t\ge u`$. There are only finitely many pieces for fixed $`k`$, so the smallness bound on $`u`$ can be common. Summing gives

```math
P(uq^{-k})\le 2C P(q^{-k}) N_k^{-\gamma} P(u).
```

Let $`d=\limsup_{u\downarrow0}\log P(u)/\log(1/u)\in[0,1]`$. Iterating the estimate at fixed $`k`$, starting at radii in a fixed interval $`[u_0 q^{-k},u_0]`$ below the threshold, gives

```math
d\le\frac{\log(2C P(q^{-k}))-\gamma\log N_k}{k\log q}.
```

As $`k`$ tends to infinity the upper limit on the right is at most $`d-\gamma\log(2)/(m\log q)`$, a contradiction. This proves the claim.

## From the signed orbit to upper gaps

Here we give the two-remainder argument explicitly, following the maximal-gap method of the [earlier sparse proof](https://github.com/1337isnot1337/solved-conjectures/blob/31821b550975a3a122f77017c58a57c3ac3f4ed9/results/komornik-upper-gaps/sparse-remainders.md).

The sets $`P_j`$ have endpoints $`0,R(q^j-1)`$ and gaps at most one. Induct using $`P_{j+1}=P_j\cup(q^j+P_j)`$ and $`R(q^j-1)\ge q^j-1`$. Let $`D(H)`$ be the supremum over all $`P_j`$ of the consecutive gaps with both endpoints at least $`H`$ from both extremes of $`P_j`$. Then $`D=\lim_{H\to\infty}D(H)`$ exists in $`[0,1]`$ and bounds the limit superior of the gaps of $`X`$, since any consecutive pair of $`X`$ remains consecutive in every sufficiently long $`P_j`$.

A binary digit sends $`x`$ to $`qx-a`$ for $`a\in\{0,1\}`$. The inverse maps preserve $`[0,R]`$. In the coordinate $`y=2x-R`$ the two moves are $`qy\pm1`$. Choose $`h\gt 0`$ with $`R-2h\gt 1`$. From any $`x\in[h,R-h]`$ we may reach $`|y|\le q^{-2}`$ in at most $`K_0`$ moves, with $`K_0`$ uniform. Indeed the smaller absolute value choice sends $`s=|y|`$ to $`|qs-1|`$, which has a uniform positive decrease on $`[q^{-2},R-2h]`$ because $`q^2\lt q+1`$.

From this position use the two prefixes $`10`$ and $`01`$. Write $`x_1,x_2`$ for the resulting remainders and put $`Y=x_1+x_2-R`$, $`r=x_2-x_1`$. Initially $`Y=q^2 y`$ and $`r=q-1`$, so $`|Y|\le1`$. A signed digit $`e`$ is implemented by choosing binary digits whose second minus first equals $`e`$. It sends $`r`$ to $`qr-e`$. A nonzero $`e`$ sends $`Y`$ to $`qY`$, and at zero we may choose $`qY\pm1`$.

**Every signed block preserves the possibility of $`|Y|\le1`$ at its end.** For the block $`0`$ take the smaller absolute value. For either signed block of length three the possible values are $`q^3Y\pm q\pm1`$. The four shifts in increasing order have gaps at most two, and their extreme magnitudes are $`q+1`$. Since $`q^3\lt q+2`$, their closed unit neighborhoods cover $`[-q^3,q^3]`$. This proves the assertion for both signs.

By the claim we can therefore realize arbitrarily small nonzero final $`|r|`$ while keeping $`|Y|\le1`$. Both remainders $`(R+Y\pm r)/2`$ are in $`[\theta,R-\theta]`$ for $`\theta=(R-1)/4`$ when $`|r|\lt (R-1)/2`$. Checking only their endpoints suffices by the inverse maps.

Suppose $`D\gt 0`$. For each such signed word of length $`n`$ choose the largest integer $`N`$ such that

```math
q^{N+K_0}|r|\le D/2 .
```

As $`|r|\to0`$ we have $`N\to\infty`$. Put $`s=N+K_0+2+n`$. Take consecutive gaps in $`P_j`$ of length $`g`$ tending to $`D`$, with midpoint $`z`$ arbitrarily far from both extremes. For fixed $`s`$ we can require $`j\ge s`$ and

```math
 h\le z/q^s\le \max P_{j-s}+R-h .
```

By the unit gap bound and $`R-2h\gt 1`$ some $`p\in P_{j-s}`$ has $`x=z/q^s-p\in[h,R-h]`$. Use $`i\le K_0`$ centering moves followed by the two prefixes and the chosen signed word. This leaves $`l=N+K_0-i`$ places. Each path, including the higher digits of $`p`$, gives a translate of $`P_l`$ inside $`P_j`$. Subtract its translation from $`z`$. The two resulting centers are $`q^l`$ times the final remainders. Thus each is in $`q^l[\theta,R-\theta]`$ and lies at the center of an open interval of length $`g`$ missing $`P_l`$. Their separation satisfies

```math
 D/(2q^{K_0+1})\lt q^l|r|\le D/2.
```

Choose $`g`$ sufficiently close to $`D`$ for each word. These two open intervals overlap and give an empty interval longer than $`D+D/(4q^{K_0+1})`$. As $`N\to\infty`$ the enclosing consecutive pair in $`P_l`$ recedes from both extremes by the margin $`\theta`$ and the unit gap bound. This contradicts the definition of $`D`$, proving the theorem.
