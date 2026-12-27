# The two-row inequality under a bound on bottom-row gaps

OpenAI Codex and Cinna Davis

Let $`[n]=\{0,\ldots,n-1\}`$ and $`A,B\subseteq[n]\times[2]`$, with $`(0,0)\in B`$. For a set $`S`$ in the nonnegative quadrant define

```math
 \sigma(S)=\min_{1\le m\le n,\ j=1,2}
 \frac{|S\cap([m]\times[j])|}{mj}.
```

Write $`S_i`$ for the columns in row $`i`$, so row zero is the bottom. All sums are ordinary sums. Fix positive integers $`r\lt k`$ and put $`\alpha=\sigma(A)`$, $`\beta=\sigma(kB)`$ and $`q=r/k`$.

**Theorem.** Suppose $`\alpha\gt0`$. List the columns of $`A_0`$ in increasing order, starting at zero, and append $`n`$. If every consecutive difference is at most $`1/\alpha`$, then

```math
 \sigma(A+rB)\ \ge\ \alpha^{1-q}\beta^q .
 \tag{1}
```

This is a partial answer to [Bulinski, Question 7.3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p34/pdf/#page=29). It applies at all orders and all ratios $`\beta/\alpha`$. No further condition on the top starting row or on the summands is imposed. For instance, when $`n`$ is a multiple of $`a`$ and $`A_0`$ consists of all multiples of $`a`$ in the box, the gap hypothesis holds for every choice of $`A_1`$ since $`\alpha\le1/a`$.

The idea is to work in the interval from each bottom start to the next one. For most orders the count of iterated sums from that one start suffices. In the critical two-step estimate we count the top starts in the interval too. Whenever such a start coincides with a top increment, a whole row of pair sums must either occur at the intermediate step or be lost from the final count.

## 1. Prefix counts of iterated sums

Fix any width $`d`$ between $`1`$ and $`n`$, put $`Q=[d]\times[2]`$ and write $`H_i=|iB\cap Q|`$. We use the following consequence of Macaulay's theorem.

**Lemma 1.** If $`j\ge2`$ and $`H_j\ge2`$, then

```math
 H_k\ \le\ 2(H_j/2)^{k/j}\qquad(k\ge j),
 \tag{2}
```

except possibly when $`j=2`$ and $`H_2=3`$. In this exceptional case $`H_k\le k+1`$.

**Proof.** The sequence $`H_i`$ is the Hilbert function of a standard graded algebra. Over any field take the subalgebra generated in degree one by $`t x^a y^b`$ for $`(a,b)\in B`$ inside the ring of polynomials in $`t,x,y`$ modulo $`(x^d,y^2)`$, using the degree in $`t`$. The surviving monomials in each degree give exactly the distinct points being counted. Also $`H_i`$ is nondecreasing since the origin belongs to $`B`$.

We use [Macaulay's theorem](https://arxiv.org/pdf/2310.10241#page=4) and [its condensed form, Theorem 3.7](https://arxiv.org/pdf/2006.08998#page=8). If $`H_i\le i`$ then $`H_{i+1}=H_i`$, since the expansion in binomial coefficients uses just terms $`\binom{a}{a}=1`$, which stay one under the Macaulay operation. Otherwise write

```math
 H_i=\binom{i+x}{i}=\prod_{b=1}^i(1+x/b),\qquad x\ge1.
```

The condensed bound gives $`H_{i+1}/H_i\le1+x/(i+1)`$. For $`i\ge3`$,

```math
 \frac{(1+x/(i+1))^i}{\prod_{b=1}^i(1+x/b)}
 \ \le\ \frac{(1+1/(i+1))^i}{i+1}\ \le\ 1/2.
```

The first inequality follows since each factor in the quotient decreases. For the second check $`i=3,4`$ directly, and for $`i\ge5`$ use $`(1+1/(i+1))^i\lt\exp(1)\lt3`$. For $`i=2`$ and $`H_i\ge6`$ one has $`x\ge2`$, so the same quotient is at most $`25/54`$. At $`H_2=4,5`$, the ordinary Macaulay bound gives $`H_3\le5,7`$, respectively, by writing $`H_2=\binom32+\binom b1`$ with $`b=1,2`$. These also give $`H_3\le2(H_2/2)^{3/2}`$. Thus $`(H_i/2)^{1/i}`$ is nonincreasing from $`i=j`$ onwards in the asserted range. If $`H_2=3`$, the bound $`H_i\le\binom{i+1}i=i+1`$ follows by induction from the condensed bound. This proves Lemma 1.

## 2. A local two-step count

For the same box $`Q`$, take any $`D\subseteq Q`$ containing the origin and any set $`V`$ of $`v`$ top-row starts in $`Q`$. Let $`M`$ be the number of points of a subset of $`Q`$ containing both $`D`$ and $`(V+D)\cap Q`$. Here $`V`$ consists of points with second coordinate one. We claim

```math
 M\ge 1+v,\qquad
 M-\frac v2\ \ge\ \sqrt{2|2D\cap Q|}-\frac12 .
 \tag{3}
```

The first inequality uses the origin. To prove the second, put $`m=|D|`$, let $`a`$ be the number of its top points and put

```math
 l=|V\cap D|,\qquad b=M-m,\qquad
 \rho=(v-2b)_+,\qquad
 E=\binom{m+1}2-|2D\cap Q|.
```

We have $`b\ge v-l`$ since all the starts are counted. Therefore when $`\rho\gt0`$ we have $`\rho\le l-b`$ and in particular $`\rho\le a`$.

Among unordered pairs from $`D`$ with repetition, all $`\binom{a+1}2`$ top-top pairs are lost. For each point of $`V\cap D`$ pair it with each of the $`m-a-1`$ nonzero bottom points. These pairs, when their sums are in the box, give points already counted in $`M`$. At most $`b`$ distinct new sums can arise beyond $`D`$ itself. Sums in $`D`$ were already given by the pairs involving the origin. Hence

```math
 E\ge\binom{a+1}2,\qquad
 E\ge\binom{a+1}2+l(m-a-1)-b.
```

We deduce $`2E\ge m\rho`$. It suffices to consider $`\rho\gt0`$. If $`m-a=1`$, use the first bound. Otherwise the second and $`b\le l-\rho`$ give

```math
 E\ge \binom{a+1}2+l(m-a-2)+\rho
 \ge \binom{a+1}2+\rho(m-a-1)
 \ge \rho\left(m-\frac{a+1}{2}\right)\ge m\rho/2 .
```

Thus $`2|2D\cap Q|\le m(m+1-\rho)\le(m+(1-\rho)/2)^2`$. Since $`M-v/2\ge m-\rho/2`$, this proves (3).

## 3. Applying the interval estimates

We may assume $`\beta\gt\alpha`$ by containment. Write

```math
 w=\beta/\alpha,\quad z=w^q,\quad \eta=\alpha z .
```

By [the earlier path-cut estimate](https://github.com/1337isnot1337/solved-conjectures/blob/bef289244efc7a2cc443c2aa503d7c76398fab1f/research/bulinski-rectangular-density/LAYERS.md) we may assume $`w^{1-q}\gt2`$. The bottom prefix test alone always gives the required bound on the bottom row. Indeed, in a one-row prefix every lower set is a prefix, so the lower-set cut in [Section 2 of that proof](https://github.com/1337isnot1337/solved-conjectures/blob/bef289244efc7a2cc443c2aa503d7c76398fab1f/research/bulinski-rectangular-density/LAYERS.md#2-endpoint-cuts-in-a-rectangle) works with price $`w`$.

Take any width $`N\le n`$. Split $`[N]`$ at all bottom starts before $`N`$. Every resulting interval begins with a bottom start. Take one such interval of length $`d`$ and put

```math
 u=\alpha d\le1,\qquad R=2z.
```

As in Section 1 let $`H_i=|iB\cap([d]\times[2])|`$. In particular $`H_k\ge2\beta d=2wu`$. Write $`M`$ for the total number of points of $`A+rB`$ in this interval on the two rows, and $`v`$ for the number of top starts there. Translate the interval back to zero. With $`D=rB\cap([d]\times[2])`$, the hypotheses of (3) hold because there is a bottom start at the left end. Also $`|2D\cap Q|=H_{2r}`$ by nonnegativity.

If $`k\lt 2r`$, we show directly that $`M\ge Ru`$. If $`H_k\le2H_r`$ then $`M\ge H_r\ge wu\ge Ru`$ since $`w/z\gt2`$. Otherwise $`H_r\ge2`$ and the exception $`r=2,H_2=3`$ is impossible as then $`k=3,H_3\le4`$. Lemma 1 gives

```math
 M\ge H_r\ge 2(H_k/2)^q\ge R u^q\ge Ru.
```

Suppose now that $`k\ge 2r`$, so $`q\le1/2`$. We will show, subject to the exception handled below, that

```math
 M\ \ge\ (1+v)/2+(R-1)u.
 \tag{4}
```

If $`(R-1)u\le1/2`$, this follows from $`M\ge1+v`$. This includes $`H_{2r}=1`$, since then $`H_k=1`$ by the origin and nonnegativity, and $`w\gt R`$. In the remaining cases, if (2) applies with $`j=2r`$, then

```math
 M-v/2\ \ge\ \sqrt{2H_{2r}}-1/2
 \ \ge\ R u^q-1/2.
```

For $`u\in[1/(2(R-1)),1]`$ we have

```math
 R u^q\ \ge\ 1+(R-1)u.
 \tag{5}
```

Indeed, by concavity it suffices to test the endpoints. Equality holds at one. At the other endpoint the left side is $`R/(2(R-1))^q`$, increasing for $`R\ge2`$. Since $`w^{1-q}\gt2`$, we have $`R\ge R_0=2^{1/(1-q)}`$. At $`R_0`$ the expression equals $`2/(2(1-1/R_0))^q\ge 2/\sqrt{3/2}\gt3/2`$, using $`R_0\le4`$. This proves (4) here.

## 4. The small exceptional counts

It remains to consider $`r=1`$, $`H_2=3`$. At $`k=2`$ no appeal to Lemma 1 is needed, since (2) at $`k=j`$ is an identity. Take $`k\ge3`$. If $`H_k=3`$ then (2) holds as well. If $`H_k\gt3`$, exactly two points of $`B`$ lie in the interval box, the origin and a positive horizontal increment $`(a,0)`$. Indeed $`H_1=3`$ would mean the truncated set is already stable under adding $`B`$, while $`H_1=1`$ or a single nonzero increment on top would prevent $`H_2=3`$. Thus $`M\ge 2+v`$ and $`2wu\le H_k\le k+1`$.

For $`k=3`$, $`w\gt2^{3/2}`$ gives

```math
 (R-1)u\le 2(2w^{1/3}-1)/w\le2-1/\sqrt2\lt3/2.
```

For $`k\ge5`$ the function $`(2w^{1/k}-1)\min(1,(k+1)/(2w))`$ is largest at $`w=(k+1)/2`$. There it is at most $`3/2`$ since $`(k+1)/2\le(5/4)^k`$, true at five and preserved on incrementing $`k`$. This proves (4) for these cases.

For $`k=4`$, if (4) fails in even one interval, then

```math
 3/2\lt(2z-1)u\le \frac{5(2z-1)}{2z^4}.
```

In particular $`3z^4\lt10z-5`$, which implies $`z\lt4/3`$ by substitution and monotonicity beyond $`4/3`$. Also $`H_4=5`$, since $`H_4\le4`$ would give (2). Thus $`4a\lt d`$ in this interval and $`\theta=\alpha a\lt1/4`$.

Use this same horizontal increment in all intervals of the chosen prefix. Write $`h`$ for the number of intervals and $`L=\alpha N`$. Each interval of normalized length $`u\gt\theta`$ contains at least one new bottom point, disjoint from $`A`$. The indicator of this condition is at least $`(u-\theta)/(1-\theta)`$ since $`u\le1`$. The total on the two rows is therefore at least

```math
 \max(2L,h)+\frac{L-\theta h}{1-\theta}
 \ \ge\ 2L+\frac{1-2\theta}{1-\theta}L
 \ \ge\ 8L/3\gt2zL.
```

The minimum over $`h`$ is at $`2L`$ since $`\theta\lt1/2`$. This finishes the only case where we did not obtain the interval estimate.

Finally, summing (4) uses $`\sum (1+v)=|A\cap([N]\times[2])|\ge2\alpha N`$. The result is at least $`R\alpha N=2\eta N`$, exactly as when we sum $`M\ge Ru`$ for $`k\lt2r`$. This proves (1) at every width.

[Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1411) · [Unrestricted starts for a range of ratios at the midpoint](TENTS.md)
