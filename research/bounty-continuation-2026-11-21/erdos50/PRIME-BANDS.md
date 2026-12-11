# Removing a power range of primes at a differentiability point

**Research theorem toward [Erdős 50](https://www.erdosproblems.com/50).** The [source note](SOURCES-DECEMBER.md) specifies the exact problem and inputs. This argument strengthens the necessary [inverse-scale cutoff](inverse-scale-cutoff.md). It does not exclude all finite positive derivatives.

## Result

Write $`B_p`$ for independent Bernoulli variables of means $`1/p`$ and put

```math
 b(v)=\log(v/(v-1)),\quad
 Y=\sum_p B_p b(p),\quad Y_z=\sum_{p\le z} B_p b(p).
```

The series is finite almost surely by the expectation bound. The distribution of $`e^{-Y}`$ is Schoenberg's distribution. Suppose its cumulative function has finite derivative $`D`$ at $`0\lt x\lt1`$. Set $`y=-\log x`$ and $`d=xD`$. For a bounded interval $`I`$ write $`y+hI=\{y+ht:t\in I\}`$.

**Power cutoff.** For every fixed $`30/43\lt a\lt1`$,

```math
 \lim_{h\downarrow0}
 \frac{\Pr(Y_{h^{-a}}\in y+hI)}{h}=d|I|.
 \tag{1}
```

In particular, at resolution $`h`$ one may cut off at $`h^{-0.7}`$. The mean of the discarded tail is now much larger than $`h`$. The proof uses differentiation of the *full* distribution together with averaging over prime shifts.

**Conditional law.** Suppose $`d>0`$ and $`I`$ has positive length. Given $`Y\in y+hI`$, the numbers of selected primes in any fixed disjoint ranges

```math
 h^{-\alpha_i}\lt p\le h^{-\beta_i},
 \qquad a\le\alpha_i\lt\beta_i\le 1
```

converge jointly to independent Poisson variables of means $`\log(\beta_i/\alpha_i)`$. Thus the limiting probability of no selection in $`(h^{-a},1/h]`$ is $`a`$.

## 1. A uniform average over one prime

Let $`\mu`$ be the law of $`Y`$. Differentiability after the change of variables gives

```math
 P\mu(y+J/P)=d|J|+o(1)
 \tag{2}
```

uniformly for intervals $`J`$ in any fixed compact set. This follows by subtracting two values of the distribution function, each with a uniform first-order remainder there. Consequently the same convergence holds against any family of functions of uniformly bounded variation and uniformly bounded size supported on that compact set, by integration by parts.

Take a nonnegative continuously differentiable function $`\psi`$ of compact support. Fix $`C`$ and $`c\in\{1,2\}`$. Uniformly for

```math
 h^{-a}\le P\le 1/h,\qquad P\lt Q\le2P,\qquad |u|\le C/P,
```

we claim that

```math
 \sum_{P\lt p\le Q}\frac1p
 \int\psi\left(\frac{z+u+c b(p)-y}{h}\right)d\mu(z)
 =h d\left(\int\psi\right)\sum_{P\lt p\le Q}\frac1p
   +o(h/\log P).
 \tag{3}
```

First replace the prime sum at fixed $`z`$ by the integral with weight $`dv/(v\log v)`$. Put $`L=P^2 h`$. The weight inside the sum is supported on an interval of length $`O(L)`$ in $`[P,Q]`$ by $`b'(v)=-1/(v(v-1))`$. Its supremum and total variation, including the factor $`1/v`$, are $`O(1/P)`$. Indeed the argument of $`\psi`$ is monotone. Since

```math
 L\ge P^{2-1/a},\qquad 2-1/a>17/30,
```

[Guth and Maynard, Corollary 1.3](https://arxiv.org/pdf/2405.20552#page=2) gives prime-count discrepancy against $`dv/\log v`$ of $`o(L/\log P)`$ on **every** such interval and its subintervals. To spell out the uniformity, fix $`17/30\lt\theta\lt\min(2-1/a,0.99)`$. Intervals of length at most $`P^\theta`$ cost $`O(P^\theta)`$ trivially. For longer intervals one uses the corollary directly up to length $`P^{0.99}`$, splitting still longer intervals into pieces with lengths between $`P^{0.99}/2`$ and $`P^{0.99}`$. Replacing the logarithm at the left endpoint on each piece by the variable logarithm costs a relative $`O(1/\log P)`$ or less. Partial summation now gives an error $`o(Ph/\log P)`$ at fixed $`z`$. Only $`|z-y|\ll 1/P`$ contributes. By (2) the integrated error is $`o(h/\log P)`$.

It remains to evaluate the continuous integral, including when $`Ph`$ tends to zero. Put $`r=P(z-y)`$, $`s=cP b(v)`$, $`\tau=Ph`$, and let $`\nu_P`$ be $`P`$ times the law of $`P(Y-y)`$. The transformed positive weight, after reversing limits, is $`k(s)\,ds/\log P`$ with

```math
 k(s)=\frac{(v-1)\log P}{cP\log v}
 \quad(cP b(Q)\le s\le cP b(P)),
```

extended by zero. These kernels are uniformly bounded with bounded variation and common compact support. The substitution $`w=(r+Pu+s)/\tau`$ makes the integral

```math
 \frac{h}{\log P}\int\psi(w)
 \left(\int k(\tau w-Pu-r)\,d\nu_P(r)\right)dw.
```

The inner integral is $`d\int k+o(1)`$ uniformly by (2), since $`\tau\le1`$ and $`w`$ ranges over a fixed compact set. This gives the main term of (3) with $`\int_P^Q dv/(v\log v)`$ in place of the sum. The ordinary prime number theorem and partial summation give a uniform difference $`o(1/\log P)`$, proving (3).

## 2. Several selected primes

Fix $`k\ge1`$ and one allowed range for each of $`k`$ ordered prime variables. Initially consider distinct tuples, one variable per specified range, and coefficients $`c_i\in\{1,2\}`$. Then

```math
 \sum_{\rm distinct}\frac{
 \mathbf E\,\psi\big((Y+\sum_i c_i b(p_i)-y)/h\big)}
 {p_1\cdots p_k}
 =h d\left(\int\psi\right)
   \prod_i \log(\beta_i/\alpha_i)+o(h).
 \tag{4}
```

Here the ranges may coincide. Partition the union into intervals with upper endpoint at most twice the lower, splitting at each range endpoint. There are $`O(\log(1/h))`$ intervals. For a tuple of intervals choose one with least lower endpoint $`P`$. Fix the other primes. Their shifts together are $`O_k(1/P)`$, so (3) applies to this variable. The sum of the reciprocal weights in each other interval is $`O(1/\log(1/h))`$. Thus the errors sum to $`o(h)`$ over all interval tuples. This proves (4) first without distinctness by Mertens' prime sum theorem. Tuples with two variables in the same partition interval occupy only $`O_k((\log(1/h))^{k-1})`$ interval tuples, each contributing $`O_k(h/(\log(1/h))^k)`$. By positivity their removal, or just removal of coincident primes, costs $`o(h)`$.

For a distinct tuple let $`Y^*`$ omit its primes. For any shift $`v`$ let $`G(v)=\mathbf E\,\psi((Y+v-y)/h)`$ and define $`G^*(v)`$ using $`Y^*`$. The probability that none of the omitted primes is selected is $`1-O_k(h^a)`$, so $`G^*(v)\le(1+O_k(h^a))G(v)`$. Expanding over their selection patterns therefore gives

```math
 |G^*(v)-G(v)|\ll_k h^a
 \sum_{S\subseteq\{1,\dots,k\}}G\left(v+\sum_{i\in S} b(p_i)\right).
```

Taking $`v=\sum_i b(p_i)`$ and applying (4) to the right shows that replacing $`Y`$ by $`Y^*`$ in the all-ones case costs $`o(h)`$ in the weighted sum. The resulting sum is precisely the expectation of the local test times the corresponding product of falling factorials of the counts, by independence. For zero factors use (2).

Approximation of the interval indicator from above and below by nonnegative smooth functions proves the same formula for $`I`$. Dividing by $`\Pr(Y\in y+hI)\sim dh|I|`$ gives every joint factorial moment of the asserted independent Poisson law. The law has a moment generating function near the origin, so the method of moments applies.

## 3. Removing the tail

Write $`H=1/h`$. If the band $`(H^a,H]`$ is vacant, the remaining variable has law $`Y_{H^a}+Z_H`$, with $`Z_H=Y-Y_H`$ independent of the prefix. The unconditional vacancy probability tends to $`a`$ by Mertens' product theorem. The conditional vacancy probability just proved has the same limit. Thus $`Y_{H^a}+Z_H`$ has local mass $`dh|I|+o(h)`$ in $`y+hI`$. If $`d=0`$, the same assertion follows by domination by the full law divided by the vacancy probability.

For clarity, $`\mathbf E Z_H\ll h/\log H`$ by dyadic summation. The law of $`Y_{H^a}+Z_H`$ assigns $`O(r)`$ mass to $`[y-r,y+r]`$ for all sufficiently small $`r`$, uniformly in $`h`$, again by domination. By independence and $`\Pr(Z_H\le h)=1-o(1)`$ the prefix alone obeys the same bound for $`r\ge h`$. Conditioning on $`Z_H=z`$, the change in a compactly supported Lipschitz test at scale $`h`$ is bounded in expectation by

```math
 O_\psi\big((h+z)\min(1,z/h)\big)=O_\psi(z).
```

Indeed the prefix must be within $`O_\psi(h+z)`$ of $`y`$, and for large $`z`$ the bound is trivial. Averaging gives $`o(h)`$ and smooth approximation proves (1).

## What would still suffice

For any one $`a\in(30/43,1)`$, it now suffices to rule out the simultaneous flat limits (1) with $`d>0`$ for the discrete prefixes at resolution $`z^{-1/a}`$. Such a limit requires many small atoms. Excluding a single large atom or using singularity almost everywhere leaves the aggregate question unresolved.
