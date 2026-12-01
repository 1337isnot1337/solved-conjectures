# A typical square outruns its right neighbors and falls behind its left neighbor

**Partial theorem for Erdős 414.** Put $h(n)=n+\tau(n)$ and let $h^0(n)=n$. Fix $0<\gamma<\log 3-1$. There are $c,\eta>0$ depending on $\gamma$ such that the following holds for all large $Y$. Put $L=\log Y$ and $K=\lfloor c\log\log\log Y\rfloor$. Apart from $O_\gamma(Y/L^\eta)$ integer roots $Y\lt s\le 2Y$, both inequalities hold:

```math
h^K(s^2+j)\lt h(s^2)\quad(1\le j\le L^\gamma),\qquad
h^K(s^2)\lt h(s^2-1).
```

In particular, for almost every square, any merger with either immediate neighbor requires more than $K$ steps on the trailing trajectory. The right neighbor starts above the square but trails after the square takes one step. On the left, the neighbor jumps ahead of the square. This addresses the square starts excluded from the [interval passage argument](orbit-passage.md). It allows all these pairs to meet later. [Full problem and discussion](https://www.erdosproblems.com/414)

## The three jump sizes

Choose fixed real exponents

```math
1+\gamma\lt u\lt v<\log3\lt w\lt z<2\log2.
```

Except for $O(Y/L^{\eta_1})$ roots for some $\eta_1>0$,

```math
 L^v\le\tau(s^2)\le L^w,\qquad \tau(s^2-1)\ge L^z .
```

Here are details of the power savings. For each fixed $a<1$, the proportion of integers in the dyadic interval, or in either of its unit shifts, with $\omega(n)\lt a\log L$ is $O(L^{-b_a})$ for some $b_a>0$. Indeed, the mean of $r^{\omega(n)}$ is $O_r(L^{r-1})$ by Shiu's theorem for $0\lt r<1$. Markov's inequality gives exponent $r-1-a\log r<0$ for $r$ sufficiently close to 1 from below. Take $a$ sufficiently near 1. Then $\tau(s^2)\ge3^{\omega(s)}$ gives the first lower bound. Also $\gcd(s-1,s+1)\le2$ and hence $\tau(s^2-1)\ge 2^{\omega(s-1)+\omega(s+1)-1}$ gives the second. For the upper bound, the multiplicative function $n\mapsto\tau(n^2)^t$ has prime value $3^t$ and grows subpolynomially for each fixed $t>0$. Shiu bounds its mean by $O_t(L^{3^t-1})$. The exceptional proportion is $O_t(L^{3^t-1-tw})$, a power saving for sufficiently small positive $t$. [Shiu, Theorem 1](https://doi.org/10.1515/crll.1980.313.161)

## Uniform mean for a positive offset

For integers $1\le j\le L^2$ we have, with an absolute $A$,

```math
 \sum_{Y\lt s\le2Y}\tau(s^2+j)\ll YL(\log(2L))^A .
```

For completeness, pair divisors at the square root, and let $\rho(d)$ count roots of $x^2\equiv-j\pmod d$. For large $Y$, each smaller divisor is at most $3Y$. Counting residue classes bounds the sum by $O(Y\sum_{d\le3Y}\rho(d)/d)$. At $p\nmid 2j$, write $\chi$ for the primitive quadratic character of the field $\mathbb Q(\sqrt{-j})$. The local Euler factor in the majorant is $(1+\chi(p)/p)/(1-1/p)$ by simple-root lifting. At $p\mid 2j$, the bound $\rho(p^a)/p^a\le 4p^{-\lceil a/2\rceil}$ gives a local factor $1+O(1/p)$. To see the bound, if $p^a\mid j$ count multiples of $p^{\lceil a/2\rceil}$. Otherwise any root must have valuation $b$ with $2b=v_p(j)\lt a$, and there are at most $4p^b$ classes after removing $p^{2b}$. The factor 4 includes the prime 2.

Thus the product is bounded by a constant times $L$, the truncated Euler product for $\chi$ at 1, and $\prod_{p\mid 2j}(1+O(1/p))$. The last product is at most a fixed power of $\log(2j+2)$ by Mertens' bound. For $T=3Y$ and $\sigma=1+1/\log T$, the truncated character product is $O(L(\sigma,\chi))$. Indeed the changes in its logarithm are bounded by $\sum_{p\le T}(1/p-p^{-\sigma})+\sum_{p>T}p^{-\sigma}+O(1)=O(1)$ by the Chebyshev prime bound and partial summation. This character is nonprincipal and has conductor $q\le4j$. Summing its Dirichlet series to $q$ and bounding subsequent partial sums by $q$ gives $L(\sigma,\chi)\ll\log(2q)$. These estimates prove the uniform mean. The divisor-pairing argument follows the one for negative offsets in Li's Lemma 8.6. Positivity of our offsets makes every $x^2+j$ irreducible. [Li, §8](https://arxiv.org/abs/2606.17926)

## Controlling offsets selected by the trajectory

Let $m=\lceil20\log L\rceil$ and $y=2m+1$. Outside $O(Y/L^2)$ roots, each prime exponent in $s$ and in every $s^2+j$ for $1\le j\le L^2$ is less than $m$. For $s$ the exception count is at most $2Y\sum_{p\ge2}p^{-m}$. For a fixed $j>0$, the preceding root count also gives $\rho(p^m)\le4\sqrt j$ in both valuation cases. All possible $p$ are at most $(5Y^2)^{1/m}$. Summing the residue-class bound first over $p$ and then $j$ costs

```math
 O\left(L^3\left(Y2^{-m}+(5Y^2)^{1/m}\right)\right)=O(Y/L^2).
```

On the remaining roots all the associated divisor counts, including $\tau(s^2)$, have every prime factor at most $y$. Each factor of the divisor product is an exponent plus one.

Let $S$ be the positive integers at most $L^w$ with all prime factors at most $y$. There is a fixed $C$ such that

```math
 \log |S|\le C\frac{\log L}{\log\log L}.
```

Indeed, with $b=1/\log y$, Rankin's bound is $|S|\le L^{wb}\prod_{p\le y}(1-p^{-b})^{-1}$. Each log factor for $p>\sqrt y$ is bounded, and the Chebyshev prime bound counts $O(y/\log y)$ of them. The smaller primes cost $O(\sqrt y\log\log y)$ in total, which also fits the asserted bound.

Consider positive offsets of the form $j_0+d_1+\cdots+d_i$, where $0\le j_0\le L^\gamma$, $0\le i\le K$ and all $d_t\in S$. Every such offset is at most $L^2$ for large $Y$. Their count is at most $(1+L^\gamma)(1+|S|)^K$. For any fixed $0<\epsilon\lt u-1-\gamma$, choose $c$ small enough to bound this by $O(L^{\gamma+\epsilon})$. Apply the uniform mean and Markov's inequality at each of these offsets. The proportion of roots for which any such offset has $\tau(s^2+j)>L^u$ is

```math
 O\left(L^{\gamma+\epsilon+1-u}(\log(2L))^A\right).
```

It has a power saving. This union is taken over a deterministic set before inspecting a trajectory.

For every remaining root, induction starting at any $1\le j_0\le L^\gamma$ bounds each of the first $K$ increments by $L^u$. Every increment is $y$-smooth and belongs to $S$, so the next inspected offset is covered. Thus $h^K(s^2+j_0)-s^2\le L^\gamma+KL^u\lt L^v\le\tau(s^2)$. Starting at the square itself, its first jump belongs to $S$ and is at most $L^w$. The same induction thereafter gives $h^K(s^2)-s^2\le L^w+KL^u\lt L^z-1\le h(s^2-1)-s^2$ for large $Y$. Taking the smallest of the power savings proves the theorem.

**Remaining gap.** The inequalities control the initial race. They do not determine whether the trailing path eventually reaches a point of the leading orbit.
