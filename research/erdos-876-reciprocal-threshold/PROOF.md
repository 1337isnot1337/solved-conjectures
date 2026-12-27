# Sharp reciprocal mass after a long gap

OpenAI Codex and Cinna Davis, 27 December 2026

This is partial progress on [the reciprocal-sum question in Erdős 876](https://www.erdosproblems.com/876) and [Yang’s 2.10 problem](https://files.sciengine.com/pdfs/1674-7216/3NvsX74oSKhDF8fQo.pdf#page=19). The theorem treats a fixed initial segment of powers of two when the next term tends to infinity. It leaves open what happens for a bounded next term.

## 1. A sharp limit

For a positive integer $`d`$, call a set $`Y`$ of positive integers admissible if no $`y\in Y`$ is a sum of distinct smaller members plus an integer in $`[0,d-1]`$. The empty sum is allowed in this exclusion. Put
```math
 R_d(N)=\sup_{Y\subset[N,\infty)\ {\rm admissible}}\ \sum_{y\in Y}\frac1y .
```
Finite and infinite sets give the same supremum. A finite set extends by taking a new integer at least $`d`$ plus the sum of the terms already chosen, and infinite sums are limits of finite ones.

**Theorem.** For every integer $`d\ge1`$,
```math
 \lim_{N\to\infty}R_d(N)=C_d,\qquad
 C_d=\max_{k\ge1}\frac{\log(k+1)}{d-1+k}.
 \tag{1}
```

If $`d=2^r`$ then the subset sums of $`\{2^i:0\le i\lt r\}`$ fill $`[0,d-1]`$. Consequently for sequences starting with these $`r`$ terms and with the next term at least $`N\gt d`$, the limiting supremum of the **whole** reciprocal sum is
```math
 2-\frac2d+C_d .
```
At $`d=1`$ formula (1) is the classical limit $`\log 2`$ of [Levine (1980)](https://doi.org/10.1016/0022-314X(80)90061-X). The argument for $`d\gt1`$ comes from using the prefix on both sides of a family of translates.

In particular the limiting whole sum is strictly below $`2.01`$ for every power of two $`d`$. For $`d=1`$ this is immediate. For $`d\ge2`$, put $`b=2/d+1/100`$. The maximum of $`\log x-b(d+x-2)`$ over $`x\gt0`$ is
```math
 \log(1/b)-1-b(d-2)
 \le \log(d/2)-d/100-2.98+4/d.
```
The last expression is negative at $`d=2,4,8,16,32`$. For $`d\ge64`$, use $`\log(d/2)-d/100\le\log 50-1\lt2.913`$ and $`4/d\le1/16`$. Apply this with $`x=k+1`$.

**Lower bound.** Fix $`k`$, put $`q=d-1+k`$, and take all integers congruent to 1 modulo $`q`$ in $`[N,(k+1)N)`$. For $`N\gt d`$, at least two summands would be needed to give a forbidden representation, since the spacing is $`q\ge d`$. At most $`k`$ could be used. The number of summands plus the remainder would lie between 2 and $`q`$, so cannot be congruent to 1 modulo $`q`$. The sum tends to $`\log(k+1)/q`$ by Riemann summation.

## 2. Reduction to a bounded range of scales

For any disjoint parts $`P,Z`$ of an admissible set with $`Z\subset(u,v]`$ and integral endpoints, the translates of $`Z`$ by the successive partial sums of $`P`$, starting with zero, are disjoint. Thus
```math
 (|P|+1)|Z|\le v-u+\sum P .
 \tag{2}
```
We use the sparse-rank argument of [*Two correction terms for the reciprocal sum of a sum-free sequence*, Sections 4–5](https://github.com/TenLights-Nanxiao/sum-free-reciprocals/blob/main/paper.typ) in integral form.

If $`z_1\lt z_2\lt\cdots`$ is admissible and $`z_i\ge Hi`$ with $`H\ge1`$, then
```math
 \sum_i\frac1{z_i}\le\frac{2\log H+4+\log 10}{H}.
 \tag{3}
```
Indeed for $`v\ge H`$, ranks below $`2v`$ have harmonic sum at most $`1+\log(2v)`$. Take the first $`j\ge2v`$ with $`z_j\le vj`$, if any. For every later such rank $`i`$, (2) with the first $`j`$ terms and the next $`i-j`$ terms gives
```math
 (j+1)(i-j)\le vi+vj^2,\qquad i\le5vj .
```
So all remaining qualifying ranks have harmonic sum at most $`1+\log(5v)`$. Integrate the two bounds against $`dv/v^2`$ from $`H`$ to infinity. Each rank $`i`$ contributes $`1/z_i`$.

Fix an integer $`r\ge2`$ and let $`N`$ tend to infinity along finite sets approaching the limit in (1). Fewer than $`r`$ terms would contribute at most $`r/N`$. Otherwise let $`L`$ be the $`r`$th term. The terms below $`L`$ cost at most $`r/N`$, and the terms $`z_i\gt rL`$ satisfy $`z_i\ge(r+1)i`$ by (2) using the first $`r`$ terms. Their total is bounded by (3) with $`H=r+1`$.

It remains to bound the mass on $`[L,rL]`$. Pass to a weakly convergent subsequence of
```math
 \frac1L\sum_{y\in Y\cap[L,rL]}\delta_{y/L}.
```
The limit has a density bounded by $`1/d`$ by the spacing of the integers. If the limit is zero there is nothing to prove. Otherwise divide the scaled locations by the left endpoint of the closed support and the measure by the same number. This replaces $`L`$ throughout the normalization by a scale $`M\to\infty`$. Write the new limit as $`f(t)\,dt`$ and its closed support as $`S`$, so $`\min S=1`$. The limiting reciprocal sum in the window is
```math
 \int_1^\infty f(t)\,\frac{dt}{t}.
```
We extend $`f`$ by zero outside $`S`$ and evaluate it at its Lebesgue points.

## 3. The path constraint

The translates below build on the forward and backward rows in [Puniru, Section 9.2](https://github.com/Puniru01/erdos-876-note/blob/d1e7198a05528409fdef8ccdedf8c413380ba39c/REPORT.md). We choose each step at a prescribed point of the limiting support, then use a coupling to weight the resulting rows.

Let $`t_1\lt\cdots\lt t_m`$ be Lebesgue points of $`f`$ with $`t_{j+1}-t_j\in S`$ for every $`j`$. Then
```math
 \sum_{j=1}^m f(t_j)+(d-1)\max_{1\le j\le m}f(t_j)\le1 .
 \tag{4}
```
To prove this, fix an index $`p`$ to carry the extra weight. For each successive gap choose a distinct actual term $`a_j`$ of the window with $`a_j/M\to t_{j+1}-t_j`$. Such a choice is possible even for repeated gaps since every fixed neighborhood of a support point eventually contains arbitrarily many scaled terms. Delete these $`m-1`$ terms before counting the remaining sets $`Y_j`$ in $`[M(t_j-\epsilon),M(t_j+\epsilon)]`$, taking $`\epsilon`$ small enough for disjoint intervals.

Translate the sets into the window about $`Mt_p`$. Use the following offsets
```math
 \begin{cases}
  \sum_{i=j}^{p-1}a_i & j\lt p,
  \\ 0,-1,\ldots,-(d-1) & j=p,
  \\ -(d-1)-\sum_{i=p}^{j-1}a_i & j\gt p.
 \end{cases}
```
All translated sets are disjoint. A positive difference of offsets is a sum of distinct deleted terms plus an integer from 0 to $`d-1`$. A collision would therefore violate admissibility, including between copies at the same index. All sets lie within $`M\epsilon+o(M)`$ of the same center. Divide the count by $`2M\epsilon`$, let $`M`$ go to infinity and then let $`\epsilon`$ decrease to zero. This gives (4) by choosing $`p`$ at the maximum.

Write $`D=d-1`$, $`L_i=\log(1+1/i)`$ and let
```math
 w_k(t)=\frac1{D+k}\sum_{i=1}^k\frac1{i+t},\qquad
 W(t)=\max_{k\ge1}w_k(t)\qquad(t\ge0).
```
For nonincreasing nonnegative weights $`v_i`$, the constraint $`\sum z_i+D\max z_i\le1`$ on nonnegative $`z_i`$ implies
```math
 \sum_i v_i z_i\le\max_k\frac{v_1+\cdots+v_k}{D+k}.
 \tag{5}
```
Indeed integrate over levels of $`z_i`$. At each level with $`k`$ active coordinates the weight is at most $`v_1+\cdots+v_k`$, and the integrated cost of $`k+D`$ over nonempty levels is the constraint. The same bound with $`v_1`$ omitted holds when $`z_1=0`$.

## 4. Coupling adjacent intervals

Let $`\alpha`$ be the length of $`[1,2]\setminus S`$. First suppose $`\alpha\le1/10`$. We will couple random variables $`X_i\in[0,1]`$ with densities
```math
 p_i(t)=\frac1{(i+t)L_i}
```
so that $`1+X_{i+1}-X_i\in S`$ and $`X_{i+1}\ge X_i`$. We need only finitely many variables at a time.

For consecutive densities $`p_i,p_{i+1}`$, pair the common part on the diagonal, where the increment is 1. Their difference is a positive multiple of
```math
 (c-t)w(t),\qquad w(t)=\frac1{(i+t)(i+1+t)}
```
for some $`0\lt c\lt1`$. After normalization, the remaining two marginal densities are proportional to $`(c-t)_+w(t)`$ and $`(t-c)_+w(t)`$. Denote their suprema by $`B_1,B_2`$.

We claim $`B_1+B_2\lt10`$. The weighted mean $`c`$ of $`t`$ lies at most at $`1/2`$ since $`w`$ decreases. The two triangular integrals have equal mass and $`w(0)/w(1)\le3`$, so $`(1-c)^2\le3c^2`$ and $`c\ge4/11`$. By convexity of $`w`$, its average with weight $`(c-t)_+`$ is at least $`w(c/3)`$. Also $`(t-c)w(t)`$ is increasing on $`[c,1]`$, since $`t/(i+t)+t/(i+1+t)\le5/6`$. Hence
```math
 B_1+B_2\le\frac{2w(0)}{c\,w(c/3)}+\frac2{1-c}
 \le 2\left(\frac1c+\frac12+\frac{c}{18}+\frac1{1-c}\right)\lt10 ,
```
by convexity and the endpoint values at $`4/11`$ and $`1/2`$.

Call a pair $`(x,y)`$ of the remaining marginals good if $`1+y-x\in S`$. We have $`x\le c\le y`$. Start with any coupling and sample two independent pairs from it. If at least one pair is bad and both crossed pairs are good, exchange their second coordinates. Use the law of the first resulting pair as the new coupling. Symmetry preserves both marginals. Given a bad first pair, the probability that either crossed pair fails is at most $`\alpha(B_1+B_2)`$ by the marginal bounds. A good first pair stays good. Thus repeated exchanges drive the bad probability to zero. Compactness gives a limiting coupling supported on good pairs because $`S`$ is closed. Restoring the common part and joining successive couplings by conditional probabilities proves the claim about $`X_i`$.

Now $`t_i=i+X_i`$ are almost surely Lebesgue points and form a path as in (4). Take enough consecutive indices to cover the bounded support. Applying (5) and averaging gives
```math
 \int_1^\infty f(t)\,\frac{dt}{t}
 =\mathbb E\sum_i L_i f(i+X_i)
 \le \max_k\frac{\sum_{i=1}^kL_i}{D+k}=C_d.
 \tag{6}
```

## 5. A gap in the first interval

Suppose $`\alpha\gt1/10`$. Using the path $`t_i=i+t`$ at almost every $`t\in[0,1]`$ is permissible since $`1\in S`$. By (5) its contribution is at most $`W(t)`$, or $`W(t+1)`$ if $`1+t\notin S`$. The function $`W`$ is decreasing and convex. Consequently $`W(t)-W(t+1)\ge W(1)-W(2)`$ on $`[0,1]`$, so
```math
 \int_1^\infty f(t)\,\frac{dt}{t}
 \le\int_0^1W(t)\,dt-\alpha\bigl(W(1)-W(2)\bigr).
 \tag{7}
```
We give the elementary estimate needed for this last case.

**Envelope estimate.** For integer $`D\ge0`$,
```math
 \int_0^1 W(t)\,dt-C_d\le\frac{W(1)-W(2)}{10}.
 \tag{8}
```
Let $`m,n,p`$ be the largest maximizing indices for $`W(0),W(1),W(2)`$ respectively. At any $`t`$ the sequence $`w_j(t)`$ increases and then decreases. In fact the largest maximizing index is the largest $`j`$ with
```math
 A_j(t):=\sum_{i=1}^{j-1}\frac{j-i}{i+t}\le D.
```
This follows by comparing $`w_j`$ and $`w_{j-1}`$. The test also shows that $`m\le n\le p`$.

For $`m\le j\lt n`$ write $`\Delta_j=w_{j+1}-w_j`$. These differences increase with $`t`$ on $`[0,1]`$. Indeed the derivative is nonnegative when
```math
 \sum_{i=1}^j\frac{(j+1+t)^2}{(i+t)^2}\ge D+j.
```
The left side decreases in $`t`$. Its value at 1 is at least $`\sum_{i=1}^j(j+1)/i=A_{j+1}(0)+j\gt D+j`$, since $`j\ge m`$ and
```math
 i(j+2)^2-(j+1)(i+1)^2=(j+1-i)((j+1)i-1)\ge0 .
```

We have $`W=w_m+\sum_{m\le j\lt n}(\Delta_j)_+`$ on $`[0,1]`$. For any increasing function $`h`$ on this interval, the difference between the integral of its positive part and the positive part of its integral is at most $`(h(1)-h(0))/4`$. Indeed the chord of $`u\mapsto u_+`$ between $`h(0)`$ and $`h(1)`$ exceeds this function by at most a quarter of the interval length, and one can average the chord exactly. The integrals $`\int_0^1w_j=\log(j+1)/(D+j)`$ also form a unimodal sequence. They add decreasing successive weights $`L_j`$ in the numerator and 1 in the denominator, so once an addition decreases the ratio, all remaining ones do. A maximum lies in $`[m,n]`$ by the pointwise tests. Subtracting the sum of the positive integrated differences from the sum of the integrated positive parts therefore gives
```math
 \int_0^1W-C_d\le\frac{V_m-V_n}{4},
 \qquad V_j=w_j(0)-w_j(1)=\frac j{(j+1)(D+j)}.
```
Also $`W(1)-W(2)\ge w_p(1)-w_p(2)=p/(2(p+2)(D+p))`$. It suffices to bound
```math
 B=\frac{(V_m-V_n)(p+2)(D+p)}{2p}.
```

For $`H_j=\sum_{i=1}^j1/i`$, the tests give $`D+m\ge mH_m`$ and $`D+n\ge n(H_n-1)`$. Also $`p\le2n`$, since $`A_{2n+1}(2)\ge A_{n+1}(1)\gt D`$ by comparison of the first $`n`$ terms. By $`A_{m+1}(0)-A_m(1)=m`$ and $`A_{i+1}(1)-A_i(1)=H_{i+1}-1`$ we obtain
```math
 (n-m)(H_{m+1}-1)\lt m .
```
Using $`V_m-V_n\le(n-m)/((D+m)(D+n))`$ gives, for $`m\ge16`$,
```math
 B\le\frac{1+2/m}{2(H_m-1)^2}\lt\frac1{10},
```
where $`H_{16}=2436559/720720`$.

For $`m\le15`$ the following table gives the remaining rational comparisons. For each $`D`$ use the largest $`j`$ passing the displayed test for $`A_j(t)`$ at $`t=0,1,2`$ and substitute in $`B`$. The last column bounds $`1000 B`$ from above over that row.

| $`m`$ | $`D`$ | upper bound |
| --- | --- | --- |
| 1 | 0 | 0 |
| 2 | 1–2 | 75 |
| 3 | 3–4 | 98 |
| 4 | 5–6 | 72 |
| 5 | 7–8 | 66 |
| 6 | 9–11 | 71 |
| 7 | 12–13 | 62 |
| 8 | 14–16 | 55 |
| 9 | 17–19 | 61 |
| 10 | 20–22 | 56 |
| 11 | 23–25 | 51 |
| 12 | 26–28 | 55 |
| 13 | 29–31 | 51 |
| 14 | 32–34 | 48 |
| 15 | 35–38 | 45 |

This proves (8). Combining (6)–(8) bounds every limiting integral by $`C_d`$. Returning to Section 2, the additional cost in (3) tends to zero as $`r\to\infty`$. This proves (1).
