# Counting preimages by testing the available prime factors

**Partial theorem for [Erdős 1060(i)](https://www.erdosproblems.com/1060).** Write $`f(N)`$ for the number of positive integers $k$ with $`k\sigma(k)=N`$, where $`\sigma`$ sums positive divisors. With natural logarithms we have
```math
\log\max(1,f(N))\le
  \left(0.08445+\tfrac12\log(10/7)+o(1)\right)
  \frac{\log N}{\log\log N}.
```
The coefficient is below $0.2628$. The [adaptive chain bound](README.md) gave about $0.2633632$. The question requires a coefficient tending to zero. Both that question and the proposed polylogarithmic bound remain open here.

The [September report archived by cubres](https://github.com/cubres/erdos-1060-research/blob/fc5ec4d6a77f8869ea5945bf72aa5ff752411cda/research/report-source.md), Lemma A and Theorem A, uses boxes containing at most one solution. We bound how many boxes can contain **any** solution. At a prime $q$ we compare the required valuation with the maximum the box can produce. Several tests may use the same coordinate. The proof retains all these tests, with a loss controlled by the degrees of the relevant cyclotomic polynomials.

## 1. Reduction and boxes

Put $`L=\log N`$, $`z=L/(\log L)^2`$. Fix the input exponents at primes up to $z$ and divide the target by their full contributions, leaving $M$. We consider only choices for which $M$ is integral. There are at most $`(1+L/\log 2)^{\pi(z)}`$ choices, with logarithm $`o(L/\log L)`$ by the prime number theorem. Let $P$ consist of the primes above $z$ dividing $M$. Write
```math
S_p(e)=1+p+\cdots+p^e,\quad d_p=v_p(M),\quad
w_p=\frac{\log p}{\log z},\quad D=\sum_{p\in P}d_pw_p,\quad Y=\frac{L}{\log z}.
```
A residual solution has nonnegative integer coordinates $x_p$ satisfying
```math
\prod_{p\in P}p^{x_p}S_p(x_p)=M.
```
Thus $`D\le Y`$ and $`\sum_p w_px_p\le Y/2`$. We can assume $z$ as large as needed below. In particular $`\prod_{p\in P}p/(p-1)\le4`$. Up to $L$ this follows from Mertens' product theorem since $`\log z\sim\log L`$. Primes above $L$ contribute $`O(1/\log L)`$ to the logarithm.

A box chooses at each $p$ a set of exponents whose **indices** $e+1$ form a divisibility chain. By [the comparability lemma](README.md#why-one-chain-per-prime-suffices) it contains at most one solution. Indeed, cancel the equal coordinates of two solutions. For larger and smaller exponents $a,b$ at any remaining prime, $`S_p(a)/S_p(b)`$ is integral and lies strictly between $`p^{a-b}`$ and $`p^{a-b}p/(p-1)`$. Grouping by which solution has the larger exponent gives $`AU=BV`$, where $A,B$ are the coprime products of the powers $`p^{a-b}`$ and $U,V$ are the products of the corresponding ratios. Hence $`UV/(AB)`$ is an integer square. If any coordinates differ this square is strictly between 1 and 4.

Give the choices at each coordinate nonnegative masses. Use product mass for boxes. Set
```math
t=0.7,\qquad b=0.08445,\qquad c=0.18,\qquad C=0.32.
```
Every exponent $`0\le e\le d_p`$ will be covered with mass at least $`t^{ew_p}`$. Every solution is therefore covered with mass at least $`t^{Y/2}`$. We will bound the total mass of boxes passing our necessary tests by $`\exp(bD)`$. Disjointness of the sets of boxes covering different solutions then proves the theorem.

## 2. Choices at one prime

At $`d=d_p=1`$ take $`\{0,1\}`$ with mass one. For $`d\ge2`$ use $s=t$ if $`w_p\le1.2`$, and $s=0.652$ otherwise. In both cases $`s\ge t^{w_p}`$.

Include 0 in every choice. Begin with positive exponent lists $`\{1\}`$ and $`\{2\}`$ of masses $s$ and $`s^2`$. For each $`j\in\{3,5\}`$ with $`j\le d`$, move mass $`s^j`$ from $`\{1\}`$ to $`\{1,j\}`$. Add $`\{4\}`$ of mass $`s^4`$ if available. Finally add $`\{j\}`$ of mass $`s^j`$ for every $`6\le j\le d`$. All masses are nonnegative, the total exceeds one and every positive exponent $e$ is covered with mass $`s^e`$. The two nonsingleton positive lists have indices $2,4$ or $2,6$.

Call a choice **ordinary** if $`d\ge2`$, $`w_p\le1.2`$ and its maximum is at most 5. For these coordinates put $`i=\min(d,5)`$. The ordinary choices have total mass
```math
Z_i=t+t^2+\mathbf 1_{i\ge4}t^4 .
```
For now fix which coordinates are ordinary and expose the exact choices at every other coordinate. The remaining independent choices have their ordinary masses divided by $Z_i$. Write $J_p$ for the largest exponent on a chosen list.

## 3. Necessary valuation tests

Test every $q$ with $`w_q\le1.2`$ and $`d_q=2`$ or $4$. Such a coordinate is automatically ordinary. For a box containing a solution we must have
```math
J_q+\sum_{p\ne q}v_q(S_p(J_p))\ge d_q. \tag{1}
```
Indeed $`S_p(e)`$ divides $`S_p(J_p)`$ for every allowed $e$, and $`q\nmid S_q(e)`$.

For an ordinary $p$ and a tested $`q\ne p`$, a contribution is possible only if the multiplicative order $r$ of $p$ modulo $q$ is in $`\{2,3,4,5,6\}`$. Order 1 gives no contribution since $`q>6`$. For each possible $r$ the contribution is
```math
 v_q(\Phi_r(p))\,\mathbf 1_{r\mid J_p+1},
```
where $`\Phi_r`$ denotes the cyclotomic polynomial. This follows by factoring the geometric sum, since $`q>6`$ cannot divide the indices. The degrees for the five orders are respectively $1,2,2,4,2$. Each $`\Phi_r(p)`$ has at most its degree in prime factors above $z$, with multiplicity. Indeed $`\log\Phi_r(p)/\log z\le1.2\deg\Phi_r+o(1)\lt\deg\Phi_r+1`$ uniformly in this range.

Consequently one ordinary coordinate affects at most **eleven tests**. For $`i=5`$ the degree sum is eleven and there is no test at $p$ itself. For $`i\le4`$ the degree sum is at most nine, plus at most its own test. For each $r$ the probability that $`r\mid J_p+1`$ is at most $h=0.59$, by the lists of Section 2. Summing the expected contributions from $p$ to tests other than its own gives at most
```math
\mu_i=\mathbb E J_p
=\frac{t+2t^2+2\mathbf 1_{i\ge3}t^3+
 4\mathbf 1_{i\ge4}t^4+4\mathbf 1_{i=5}t^5}{Z_i}.
```
Here the degrees for orders dividing $`J_p+1`$, excluding order one, sum to $J_p$. For an exposed coordinate the sum of its contributions to all tests is at most $`1.01w_pJ_p`$, by $`S_p(j)\le p^j p/(p-1)`$ for $`j\ge1`$. For $`J_p=0`$ it vanishes.

## 4. A bound for one test

Let $d$ be 2 or 4. Denote the fixed incoming contribution by $k$ and the random incoming sum by $R$. Write $`m=\mathbb E R`$. Under the ordinary laws, $R$ is a sum of independent Bernoulli variables of parameters at most $h$, with positive integer weights. The tested coordinate is independent of $R$.

**Lemma.** The probability of passing (1) is at most
```math
 \exp(-V_d+cm+Ck), \qquad V_2=0.31,\quad V_4=0.64 .
```

For incoming sum $l$ the failure probability $`\Pr(J_q+l\lt d)`$ is bounded below by the following functions, given in order from $l=0$ and extended by zeros.
```math
g_2=(0.58,0),\qquad g_4=(0.83,0.539,0.248,0).
```
These bounds follow directly from the ordinary masses. Both sequences are convex, meaning that their successive differences are nondecreasing.

For a lower bound on $`\mathbb E g_d(k+R)`$, replace a Bernoulli variable of integer weight $a$ by $a$ independent unit copies with the same parameter. This cannot increase the expectation, by the chord inequality on the interval from 0 to $a$ after conditioning on the other variables. Now push any two parameters strictly between 0 and $h$ apart with fixed sum until one reaches 0 or $h$. This also cannot increase the expectation. Given the other variables, the term depending on the product of the two parameters has coefficient the second difference of $g_d$, which is nonnegative.

Thus write $`m=jh+x`$ with $j$ a nonnegative integer and $`0\le x\le h`$. A lower bound for failure is $`u=A_j-xB_j`$, where for $`W_j`$ binomial with parameters $j,h$,
```math
 A_j=\mathbb E g_d(k+W_j),\qquad
 B_j=\mathbb E\bigl[g_d(k+W_j)-g_d(k+W_j+1)\bigr].
```
It suffices to check
```math
 u+u^2/2+c(jh+x)+Ck\ge V_d, \tag{2}
```
since $`-\log(1-u)\ge u+u^2/2`$. For $`j\ge7`$ or $`k\ge d-1`$ the linear charges alone suffice. Otherwise the left side is a quadratic whose minimum is at $`(1+A_j)/B_j-c/B_j^2`$ clipped to $`[0,h]`$, or at zero when $`B_j=0`$. The minima over these cases are at least $0.3146$ and $0.6426$ respectively. The [exact check](check_capacity.py) evaluates (2) using the binomial recurrence. This proves the lemma.

## 5. Combining the tests

For independent coordinates and events using each coordinate at most eleven times, the probability of their intersection is at most the product of the individual probabilities raised to $1/11$. This is the read-eleven case of Finner's inequality. To see it directly, integrate the product of indicators one coordinate at a time. Apply Hölder with eleven equal exponents to the factors using the coordinate, padding with ones. A factor already replaced by the eleventh root of an integral of its eleventh power stays in this form, with the new variable integrated too. At the end each original indicator contributes its probability to the power $1/11$.

Apply this to the tests conditional on the exposed choices. Using the lemma and summing the incoming charges by their sources gives an upper bound on the passing mass that factors across coordinates. An ordinary part at cap $i$ contributes at most
```math
 F_i=Z_i\exp\left((c\mu_i-V_i)/11\right),
 \qquad V_3=V_5=0 .
```
The negative term counts a test at this coordinate. An exposed choice of mass $a$ and maximum $j$ contributes at most
```math
 a\exp(1.01Cw_pj/11).
```
Summing over all choices of the exposed coordinates and their lists amounts to adding these bounds **at each coordinate**, then multiplying.

Here are the numerical details bounding every coordinate factor by $`\exp(bd_pw_p)`$. The [rational verifier](check_capacity.py) includes all constant comparisons.

* For $`d_p=1`$ use $`1.01C/11\lt b`$.
* For $`w_p\le1.2`$ we have $`F_i\le\exp(bi)`$ for $`i=2,3,4`$, and $`F_5\le\exp(0.404)\lt\exp(5b)`$. For $`d_p\ge6`$ add at most $`\sum_{j=6}^{d_p}0.726^j`$, since $`t\exp(1.01\cdot1.2C/11)\lt0.726`$. At six, $`\exp(0.404)+0.726^6\lt\exp(6b)`$. Subsequent increments are at most $`0.726^7\lt b\exp(6b)`$.
* For $`w_p>1.2`$ and $`d=d_p\ge2`$, every choice is exposed. Their total unweighted mass is $`s+s^2+\mathbf 1_{d\ge4}s^4+\sum_{j=6}^{d}s^j\le\exp(0.066d)`$ with $s=0.652$. Check at 2, 4 and 6, then use $`s^7\lt0.066`$. The exponential charge adds at most $`1.01Cw_pd/11`$ to the logarithm. This works because $`b-1.01C/11>0.055`$.

The product is at most $`\exp(bD)`$, as required. Since $`Y\sim L/\log L`$, Section 1 completes the proof.

## Scope and checks

The gain comes from excluding boxes whose available prime factors cannot supply the target. A box passing every local test need not have a common assignment. The tests above discard this compatibility information, and the resulting exponent still has a fixed positive coefficient.

[Issue 1560](https://github.com/1337isnot1337/solved-conjectures/issues/1560) · [Earlier sources](SOURCES.md) · [Problem record and forum](https://www.erdosproblems.com/forum/thread/1060) · [Exact check](check_capacity.py). Run `python3 -B check_capacity.py` in this directory. It uses rational arithmetic and the degree-12 Taylor polynomial for $`\exp(x)`$ on $`[0,1]`$, with remainder at most $`2x^{13}/13!`$ by comparison with a geometric series.

Research note, 12 December 2026, Cinna Davis and Codex. Author checks only, without independent review, Lean verification or external refereeing. The December 12 literature refresh found the prime-exponent reductions and the earlier chain estimates, with no resolution of the uniform question located. The [claim](https://github.com/1337isnot1337/solved-conjectures/issues/1560#issuecomment-7646779134) records limits of this bounded search.
