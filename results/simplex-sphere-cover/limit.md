# The leading constant exists and beats the simplex constant

For the closed Euclidean unit ball, or for its boundary, write $`u_n`$ for the infimum of the largest diameter of $`n+1`$ covering sets divided by two. This is the normalization of the asymptotic estimates in [Kalai, Section 4.4](https://arxiv.org/pdf/1505.04952#page=9).

**Theorem.** There is a common constant $`L`$ for the sphere and the ball such that

```math
 u_n=1-\frac{L}{n}+o(1/n),\qquad
 \frac{67}{130}\le L\le\frac{\pi e}{4}.
```

The regular-simplex construction has constant $`1/2`$. The [smooth deformation](proof.md) improves it in every dimension from five onwards but does not give this asymptotic separation. Here we use a different construction. We identify the constant by a supremum over finite dimensions, then use eight facets of a deformed four-dimensional cube to bound it from below. The exact value remains open.

## 1. Encoding a cover

Use the sphere definition of $`u_n`$ for now. Let $`b_n=\sqrt{1-u_n^2}`$. It equals the supremum of the margins $`a>0`$ for which there are $`n+1`$ odd 1-Lipschitz functions on $`\mathbb R^n`$ with

```math
 \max_i f_i(x)\ge a\|x\| \quad\text{for every }x.
```

Indeed, the corresponding sets $`\{x\in S^{n-1}:f_i(x)\ge a\}`$ cover, and for $`x,y`$ in one of them,

```math
 2a\le f_i(x)-f_i(-y)\le\|x+y\|,\qquad
 \|x-y\|\le2\sqrt{1-a^2}.
```

Conversely, in any nonempty set $`E`$ on the sphere with this diameter bound we have $`\|x+y\|\ge2a`$ for all $`x,y\in E`$. Prescribe $`h(rx)=ar`$ and $`h(-rx)=-ar`$ for $`x\in E`$, $`r\ge0`$. These prescriptions are 1-Lipschitz. For like signs use the reverse triangle inequality and for opposite signs use

```math
 \|rx+sy\|^2=(r-s)^2+rs\|x+y\|^2
 \ge a^2(r+s)^2\qquad(x,y\in E,\ r,s\ge0).
```

Extend by $`H(z)=\inf_p(h(p)+\|z-p\|)`$, with $`p`$ in the prescribed domain. The Lipschitz bound gives equality with $`h`$ there and the triangle inequality makes $`H`$ 1-Lipschitz. Use $`f(z)=(H(z)-H(-z))/2`$ to keep the prescriptions and enforce oddness. Empty sets can use the zero function. This proves the equivalence, including the bound at all radii.

For $`m\ge1`$ let $`a_m`$ be the supremum of margins for **$`m`$** odd 1-Lipschitz functions on $`\mathbb R^m`$ satisfying

```math
 \max_i |f_i(x)|\ge a\|x\| \quad\text{for every }x.
```

By the same argument this corresponds to a cover by $`m`$ antipodal pairs of sets $`E_i,-E_i`$. Taking coordinate functions gives $`a_m\ge1/\sqrt m`$.

## 2. Comparing the two problems

We show that

```math
 \lim_{n\to\infty}\sqrt n\,b_n
 =\sup_{m\ge1}\sqrt m\,a_m=c.
```

**Adding one dimension.** Take functions satisfying the positive bound at margin $`a`$ in dimension $`n`$. On $`\mathbb R^{n+1}`$ put

```math
 g_i(x,t)=\frac{f_i(x)+at}{\sqrt{1+a^2}}.
```

They are odd and 1-Lipschitz by Cauchy–Schwarz. When $`t\ge0`$ use the bound at $`x`$, and when $`t<0`$ use it at $`-x`$. The largest absolute value is at least $`a(\|x\|+|t|)/\sqrt{1+a^2}`$. Consequently

```math
 \frac{b_n}{\sqrt{1+b_n^2}}\le a_{n+1}.
```

Since $`b_n\to0`$ by the [volume bound](deficit.md), this proves the upper limit inequality.

**Repeating a fixed block.** Fix $`m`$ and an achievable absolute-value margin $`a>0`$. Write $`n=qm+\ell`$, $`0\le\ell\lt m`$. Use $`q`$ blocks of these functions, each on its own $`m`$ coordinates, and coordinate functions for a final block of dimension $`\ell`$ if nonzero. Write $`a_j'`$ for the guaranteed margin of block $`j`$, either $`a`$ or $`1/\sqrt\ell`$. Put

```math
 A=\left(\sum_j (a_j')^{-2}\right)^{1/2}
   =\sqrt{q/a^2+\ell},\qquad
 d=\min_j a_j',\qquad
 t=\frac{1}{A+2/d}.
```

The resulting $`n`$ functions on $`\mathbb R^n`$ give $`n`$ sets on the unit sphere by taking the positive levels $`f_i\ge t`$. Use one additional closed set $`R`$ where every $`f_i\le t`$. The first $`n`$ sets have the required diameter by oddness. To treat $`x,y\in R`$, split them into blocks $`x_j,y_j`$. Each function in the $`j`$-th block satisfies

```math
 -f_i(x_j)\le f_i(y_j)+\|x_j+y_j\|\le t+\|x_j+y_j\|.
```

Here the argument of a block function denotes just its own coordinates. As also $`f_i(x_j)\le t`$, the absolute-value condition gives $`a_j'\|x_j\|\le t+\|x_j+y_j\|`$. Taking Euclidean norms in the block index and using the triangle inequality gives

```math
 1\le tA+\|x+y\|/d,\qquad \|x+y\|\ge d(1-tA)=2t.
```

Thus $`b_n\ge t`$. For fixed $`m,a`$ the term $`2/d`$ stays bounded, so $`\liminf\sqrt n\,b_n\ge\sqrt m\,a`$. Taking the supremum proves the lower limit inequality. The volume bound gives $`c^2\le\pi e/2`$, in particular finiteness.

Now $`n(1-u_n)=n b_n^2/(1+u_n)\to c^2/2=L`$. For the ball, restrict any cover to its boundary in one direction. In the other direction extend the sphere cells radially to the origin. By convexity of distance in each radius this gives a maximum diameter at most the larger of the old value and one. The sphere optimum tends to two in unnormalized diameter, so the two optima agree for all sufficiently large $`n`$.

## 3. An explicit four-dimensional block

We prove $`a_4^2\ge67/260`$. Take

```math
 \tau=\frac18,\qquad C=\frac{1-\tau^2}{2(1+\tau^2)}=\frac{63}{130},
 \qquad \eta=(1,1,-1,-1).
```

For $`s\in\{-1,1\}^4`$ let $`\epsilon_s=\prod_j s_j`$. Replace the cube corner $`s`$ by the vector

```math
 (w_s)_j=s_j(1+\tau\epsilon_s\eta_j).
```

For each index $`i`$ and sign $`\sigma`$, take the following set on the unit sphere. For every $`s`$ with $`s_i=\sigma`$, form the cone generated by $`w_s`$ and the seven **partial** vectors obtained from $`s`$ by zeroing at least one coordinate but keeping coordinate $`i`$. Take the union of those cones and intersect with the sphere. These eight closed sets form four antipodal pairs since $`w_{-s}=-w_s`$.

They cover. Given a unit vector in the orthant of $`s`$, subtract the largest nonnegative multiple of $`w_s`$ that leaves a vector in that closed orthant. The remainder has at least one zero. If nonzero, choose $`i`$ at a largest absolute coordinate of the remainder. The remainder is a nonnegative combination of partial vectors keeping $`i`$, by decomposing its absolute coordinates into nested positive levels and restoring their signs. If zero, any $`i`$ works.

### Controlling an entire pair of cones

We prove $`x\cdot y\ge-C\|x\|\|y\|`$ for vectors from any two cones in the same set. This gives $`\|x+y\|^2\ge 2-2C`$ for their unit vectors and hence the claimed $`a_4^2\ge(1-C)/2`$.

Fix $`i,\sigma`$ and two sign vectors $`s,r`$ with $`s_i=r_i=\sigma`$. We will choose an orthogonal map $`R`$ depending on the cones such that

```math
 B(x,y)=x\cdot y+C x\cdot Ry\ge0
```

on all pairs of generators. Bilinearity extends this to the cones, then Cauchy–Schwarz gives the desired inequality. The choice of $`R`$ matters since a bound on the normalized inner products of the rays alone would not justify the same bound inside the cones.

**Case 1.** Suppose $`s,r`$ agree in at least one other coordinate. Use $`R`$ fixing coordinate $`i`$ and negating all the others. Thus

```math
 B(x,y)=(1+C)x_i y_i+(1-C)\sum_{j\ne i}x_jy_j.
```

If at least one generator is partial, at most two other coordinates contribute. We have

```math
 B(x,y)\ge(1+C)(1-\tau)-2(1-C)(1+\tau)>0.
```

If both are full, there is an additional positive product of size at least $`(1-\tau)^2`$. Consequently

```math
 B(x,y)\ge 2(1-\tau)^2-2(1-C)(1+\tau)^2>0.
```

**Case 2.** Suppose $`s,r`$ disagree in all three other coordinates. Now $`\epsilon_r=-\epsilon_s`$ and

```math
 \|w_s\|^2=\|w_r\|^2=4(1+\tau^2),\qquad
 w_s\cdot w_r=-2(1-\tau^2).
```

Take $`v=(w_s+w_r)/2`$ and $`R y=2(v\cdot y)v/\|v\|^2-y`$. This symmetric orthogonal map interchanges the two full generators, so $`B(w_s,w_r)=0`$.

If just one generator is full, say $`x=w_s`$, then $`B(x,y)=(w_s+Cw_r)\cdot y`$. Coordinate $`i`$ contributes at least $`1+C-(1-C)\tau`$ and at most two others contribute, each with absolute value at most $`1-C+(1+C)\tau`$. Hence

```math
 B(x,y)\ge 3C-1-(3+C)\tau=19/1040>0.
```

For two partial generators use

```math
 B(x,y)=(1-C)x\cdot y+
 \frac{2C(v\cdot x)(v\cdot y)}{1+3\tau^2}.
```

Indeed $`v_i=\sigma`$ and every other coordinate has absolute value $`\tau`$. Both factors in the numerator are at least $`1-2\tau`$. The only possible negative value of $`x\cdot y`$ is $`-1`$, which requires two identical additional positions with opposite signs. In this case the two factors have the form $`1+h,1-h`$ with $`|h|\le2\tau`$. We obtain

```math
 B(x,y)\ge -(1-C)+\frac{2C(1-4\tau^2)}{1+3\tau^2}>0.
```

This finishes all cases. By Section 2 we get $`L\ge 4a_4^2/2\ge67/130`$. This construction uses eight sets in dimension four. The [five-set optimum](global.md) in that dimension follows from a separate argument.
