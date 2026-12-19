# Gyires's inequality from small pairwise overlaps

**Partial theorem, 12 December 2026.** A sufficient condition for [Gyires's inequality](https://users.monash.edu.au/~iwanless/papers/permsurveyLAA.pdf#page=14) can be stated locally in terms of dot products of rows and of columns. It includes the normalized bipartite adjacency matrices of **all regular bipartite graphs without a four-cycle**, with no restriction on the order or degree. The unrestricted [issue 56](https://github.com/1337isnot1337/solved-conjectures/issues/56) is open.

## Statement

Let $`A`$ be a real nonnegative doubly stochastic matrix of order $`n\ge2`$, let $`G=AA^t`$, let $`s_i=G_{ii}`$, and put $`d_n=n!/n^n`$. Define integers

```math
 R(d)=\begin{cases}
 4 & d=2,
 \\ 3 & 3\le d\le10,
 \\ 4 & 11\le d\le100,
 \\ \min\{r\in\mathbb Z:r\ge5,\ 7dr\le e^{2r-1}\} & d\ge101 .
 \end{cases}
```

Assume that for each $`i`$ either $`s_i=1`$ or some integer $`d\ge2`$, allowed to depend on $`i`$, satisfies

```math
 s_i\ge\frac1d,\qquad
 G_{ij}\le\frac{1-s_i}{(d-1)R(d)}\quad(j\ne i).
 \tag{1}
```

Then

```math
 d_n\,\mathrm{per}(G)\lt\mathrm{per}(A)^2.
 \tag{2}
```

If the same condition holds for $`A^t`$, both squared Gram comparisons and the original four-term inequality are strict, by [permanent Cauchy–Schwarz](../README.md). The uniform matrix is outside (1).

For example let $`A`$ be the zero-one biadjacency matrix of a simple $`d`$-regular bipartite graph divided by $`d`$. For $`d\ge3`$ it suffices that every two vertices in the same part have at most $`d/R(d)`$ common neighbors. Indeed $`s_i=1/d`$ and $`G_{ij}`$ is the common neighbor count divided by $`d^2`$ for vertices in the first part. The transpose gives the other part. In particular if there is no four-cycle, all counts are at most one and $`R(d)\le d`$. For $`d\ge101`$ the latter follows by taking $`r=d`$ in the definition. For degrees one and two use the [diagonal dominance theorem](../dominant/README.md) and Hall's theorem. These last two degrees allow equality only at a uniform matrix. In degree two the result also follows from [Goyal's two-permutation case](https://github.com/dvgyl/math-and-theory/blob/8f1442ce2683f482365437b1ab0910f1e9a2a0d9/papers/mathematics/gyires/paper.tex).

## A lower bound valid with no overlap assumption

For **every** doubly stochastic $`A`$ of order $`n\ge2`$, write $`S=\|A\|_F^2=\mathrm{tr}(G)`$. Then

```math
 \boxed{\quad 2\log\mathrm{per}(A)-\log d_n \gt S-n .\quad}
 \tag{3}
```

Use [the repository multicolumn estimate, Lemma 1](../../nov20-independent/inequalities/explicit_eventual_zero_diagonal.md), based on [Lelarge, Theorem 4](https://arxiv.org/pdf/1507.04739v2#page=5) and the Gurvits capacity bound. For any $`1\le m\lt n`$ it bounds the permanent below by $`d_m`$ times the product of $`(1-A_{ij})^{1-A_{ij}}`$ over any $`n-m`$ columns, using the continuous value at one. Average the log bound over all such choices. Since

```math
 -(1-x)\log(1-x)\le x\sqrt{1-x},\qquad 0\le x\le1,
```

Cauchy–Schwarz with weights $`A_{ij}/n`$ gives

```math
 \log\mathrm{per}(A)\ge \log d_m-(n-m)\sqrt{1-S/n}.
```

For the scalar inequality write $`1-x=e^{-2v}`$ and use $`v\le\sinh v`$. With $`L_j=j+\log d_j`$ and $`z=1-\sqrt{1-S/n}`$, the difference of the two sides in (3) is at least

```math
 2L_m-L_n+n z^2-2mz\ge 2L_m-L_n-m^2/n.
```

Choose $`m`$ nearest to $`\sqrt{n/2}`$. For $`2\le n\le4`$ this last expression is positive by substitution with $`m=1`$. For $`n\ge5`$ we have $`1/3\le w=m^2/n\le4/5`$. For $`m=2`$ use $`5\le n\le12`$. For $`m\ge3`$ use $`2(m-1/2)^2\le n\le2(m+1/2)^2`$. The standard Robbins bounds

```math
 \frac1{12j+1}\lt L_j-\frac12\log(2\pi j)\lt\frac1{12j}
```

give $`2L_m-L_n-m^2/n\gt\frac12\log(2\pi w)-w`$. This concave function is positive at both endpoints, even with $`\pi`$ replaced by $`25/8`$. This proves (3).

## Upper bound from the rows

It now suffices to show $`\log\mathrm{per}(G)\le S-n`$. Use the [random row order entropy argument](../dominant/rows.md), following [Radhakrishnan](https://repository.ias.ac.in/57644/) and [Anari and Rezaei](https://arxiv.org/abs/1811.02933). We show that the factor for row $`i`$ can be taken to be $`e^{s_i-1}`$. This is immediate for $`s_i=1`$.

For any other row write $`s=s_i`$, $`r=R(d)`$, $`m=(d-1)r`$, $`M=m+1`$. Condition (1) implies $`m\le n-1`$. The off-diagonal entries are a convex combination of permutations of $`m`$ copies of $`(1-s)/m`$ and the remaining zeros. Indeed after rescaling by $`m/(1-s)`$ the entries lie in the unit interval and sum to $`m`$. Any two fractional entries allow a two-sided perturbation preserving the sum, so the vertices are zero-one. By row multilinearity we may use exactly the indicated row.

Assign trial weight $`u\gt0`$ to the diagonal and one to each other positive position. Define

```math
 h(u)=\frac1M\sum_{k=0}^{m}\log(u+k),\qquad
 l(u)=\frac1M\left(\log(M!)+\sum_{k=1}^{m}
 \frac{k}{m}\log\frac{u+k}{1+k}\right).
```

The two conditional upper bounds for the log row factor, according to whether the permutation uses the diagonal or another entry, are

```math
 H(s,u)=\log(s/u)+h(u),\qquad
 T(s,u)=\log((1-s)/m)+l(u).
 \tag{4}
```

In fact keep the permutation fixed and expose rows in a uniform order. The number $`k`$ of other available support positions is uniform from zero to $`m`$. In the second case the diagonal belongs to these positions with conditional probability $`k/m`$. This gives the two formulas by the relative entropy comparison in the linked argument. Thus the maximum in (4) is a valid log bound, and different rows may use different trial weights.

### It suffices to check the least diagonal

We prove that a bound $`\max(H,T)\le s-1`$ at $`s=1/d`$ for some $`u`$ suffices throughout $`1/d\le s\lt1`$, allowing $`u`$ to vary. For fixed $`s`$ the function $`H`$ decreases and $`T`$ increases with $`u`$. Their unique crossing minimizes the maximum. Write $`F(s)`$ for the common value there. In terms of the crossing weight $`u`$ the odds $`t=s/(1-s)`$ satisfy

```math
 t=\frac{u}{m}\exp(l(u)-h(u)),\qquad
 \frac{d\log t}{d\log u}=(m+u)l'(u)\gt0,
```

since $`1-u h'(u)=m l'(u)`$. These odds increase from zero to infinity as $`u`$ runs from zero to infinity, as is also seen from the finite sums. Differentiating $`F=T`$ along the crossing yields

```math
 F'(s)=\frac{u/(m+u)-s}{s(1-s)}.
```

Consequently $`F'(s)\ge1`$ exactly when $`t\le \sqrt{1+u/m}-1`$. The ratio of the left to the right of this last comparison is decreasing. Indeed by concavity of $`k/(k+u)`$ in $`k`$ and averaging from 1 to $`m`$,

```math
 (m+u)l'(u)\le\frac{m+u}{2u+m+1}
 \le\frac12\left(1+\frac1{\sqrt{1+u/m}}\right).
```

The last inequality follows from $`(m-1)\sqrt{1+u/m}\le 2u+m+1`$. The right side is the logarithmic derivative of $`\sqrt{1+u/m}-1`$ with respect to $`u`$. Thus the derivative of $`F(s)+1-s`$ can change sign only from negative to positive. As $`s`$ tends to one, $`H(s,u)`$ at the crossing tends to zero. The maximum of $`F(s)+1-s`$ on the closed interval with this limiting value occurs at an endpoint. This proves the reduction.

### Trial weights at the endpoint

For $`2\le d\le100`$ the [rational check](check.py) supplies a weight $`u`$ for each $`d`$ and verifies

```math
 h(u)-\log(du)\lt 1/d-1,\qquad
 l(u)-\log(dr)\lt 1/d-1 .
 \tag{5}
```

Its list `TRIAL[d-2]` gives $`10000u`$. The [audit](AUDIT.md) describes all logarithm bounds. These are finite scalar comparisons.

For $`d\ge101`$ take $`u=r+0.4`$. We have

```math
 \begin{aligned}
 h(u)&\le \frac{\log(M!)}M+\frac{(r-0.6)(1+\log M)}M,
 \\ l(u)&\le \frac{\log(M!)}M+\frac{r-0.6}M .
 \end{aligned}
```

For the first line write $`\log(u+k)=\log(1+k)+\log(1+(u-1)/(1+k))`$, and bound the last log by its argument minus one. Sum the harmonic numbers. For the second line use the same inequality with weights $`k/m`$.

The definition of $`r`$ ensures $`1+\log M\le2r-1.9`$, using $`M\le dr`$ and $`\log7\gt1.9`$. If $`r=5`$ use $`d-1\ge100`$. If $`r\ge6`$ then $`d-1\ge5r^2`$. Indeed by minimality $`d\gt e^{2r-3}/(7(r-1))`$. At six the right side exceeds 201, and at each increase of $`r`$ it grows by a factor exceeding five. Hence

```math
 \frac{(r-0.6)(1+\log M)}M
 \le \frac{(r-0.6)(2r-1.9)}{r(d-1)}
 \le\frac1{2.5r+1}\le\log(u/r).
```

For $`r\ge6`$ the middle comparison follows from $`(2r-1.9)(2.5r+1)\lt5r^2`$. Thus both left sides of (5) are at most

```math
 -\log(dr)+\frac{\log(M!)+r-0.6}M .
```

By the upper Stirling bound $`L_M\le\frac12\log(7M)\le r-1/2`$, using $`M\ge2`$, $`\pi\lt22/7`$ and $`\log(49/44)\gt1/12`$. On the other hand, since $`M=dr-(r-1)\ge d(r-1)`$,

```math
 M\log\frac{dr}{M}+\frac{M}{d}
 \ge 2r-1-\frac{3(r-1)}{2d}
 \gt2r-1.1\ge L_M+r-0.6.
```

Use $`\log(1+x)\ge x-x^2/2`$ and the bounds on $`d`$ above. Rearranging proves (5) for the remaining parameters. The row estimates now give $`\log\mathrm{per}(G)\le\sum_i(s_i-1)`$, and (3) proves (2).
