# A lower sieve beyond the square root for sets of bounded reciprocal cost

[Erdős–Ruzsa research](https://github.com/1337isnot1337/solved-conjectures/issues/63) · [Consequences](sparse-gaps.md) · [Sources and checks](missing-primes-audit.md)

Let $N$ be a large integer, $L=\log N$, and $\mathcal P$ a set of primes. Choose one arbitrary residue class for each selected prime. Write $S(z)$ for the count in an interval of $N$ consecutive integers avoiding the selected classes with modulus at most $z$. Put

```math
 V=\prod_{\substack{q\le\sqrt N\\q\in\mathcal P}}(1-1/q),
 \qquad
 M=\sum_{\substack{q\le\sqrt N\\q\notin\mathcal P}}\frac{\log q}{q}.
```

**Theorem.** There are absolute positive constants $c,C$ such that, uniformly in the classes and prime set,

```math
 S(\sqrt N)\ \ge\ \frac{NV}{L}\,(cM-C).
 \tag{1}
```

In particular, for every fixed $K\ge0$, primes of total reciprocal cost at most $K$ leave $`\gg e^{-2K}N`$ positions uncovered even when primes up to $`N^{1/2+c_0 e^{-K}}`$ are allowed, for an absolute $c_0>0$ and sufficiently large $N$ depending on $K$. See [the deductions](sparse-gaps.md) for the growing-budget bound, a restriction on the support of any full cover and a power saving for Jacobsthal gaps. The unrestricted conjecture allows primes up to $N$ and remains open here.

The classical lower linear sieve function vanishes at the square root. We add independent uniform classes at the omitted primes. This lets us apply the full linear sieve at the cube root and measure the improvement in the subsequent losses, prime by prime.

## 1. Filling the omitted primes

For each missing $q\le\sqrt N$ choose a class independently and uniformly modulo $q$. Retain all the original classes. Use $B(p)$ for the **expected** number left just before testing prime $p$ in increasing order, and $B_{\rm end}$ for the final expectation. At any stage the expected count is the original survivor count at that stage times the product of $1-1/q$ over the extra classes already tested. In particular

```math
 B_{\rm end}=S(\sqrt N)\frac{V_{\rm all}}{V},
 \qquad V_{\rm all}=\prod_{q\le\sqrt N}(1-1/q)\asymp L^{-1}.
 \tag{2}
```

All sums and products indexed by $q,p$ below run over primes. Put $w=N^{1/3}$ and denote the expected count after all $`q\lt w`$ by $B_0$. For each choice of the extra classes the Chinese remainder theorem identifies the survivors with the integers in a translated interval having no prime factor below $w$. The translation can be chosen positive. In this interval of length $N$ the count of multiples of every integer $d$ differs from $N/d$ by at most one.

Apply [Iwaniec, *On the error term in the linear sieve*, Theorem 1 and pp. 1–2](https://matwbn.icm.edu.pl/ksiazki/aa/aa19/aa1911.pdf) with $k=1$, $y=N$ and $s=3$. At these parameters the lower and upper main factors multiplying the Euler product are respectively $`2e^\gamma\log(2)/3`$ and $`2e^\gamma/3`$, both with error $O(1/L)$. Mertens' product estimate and averaging therefore give

```math
 \frac{N}{L}\big(2\log2-O(1/L)\big)
 \le B_0\le
 \frac{N}{L}\big(2+O(1/L)\big).
 \tag{3}
```

The theorem is used with every prime below the cutoff and with its parameter $k$ equal to one. This avoids a dependence on the product of the omitted primes in its error term.

For $w\le p\le\sqrt N$ let $D_p$ be the expected loss at $p$. If $p$ was missing then independence and monotonicity give

```math
 D_p=B(p)/p\le \frac{N}{pL}\big(2+O(1/L)\big).
 \tag{4}
```

## 2. A Selberg upper bound with uniform remainder

Fix a selected $p$ in this range. Write

```math
 t=\frac{\log p}{L},\qquad x=\frac{1-t}{2},\qquad
 Y=N^x=\sqrt{N/p},\qquad
 Q=\{q\in\mathcal P:q\lt p\}.
```

Thus $`1/4\le x\le 1/3`$ and $Y\le p$. Write $V_Q$ for the Euler product over $Q$, and $`V_p=\prod_{q\lt p}(1-1/q)`$ over all earlier primes. Let $\mathcal D$ consist of the squarefree products of primes in $Q$ strictly below $Y$, including 1, and set

```math
 G=\sum_{d\in\mathcal D}\frac1{\varphi(d)},\qquad H_Q=V_QG.
```

Here $\varphi$ is Euler's totient. We claim

```math
 D_p\le\frac{N}{p}\frac{V_p}{H_Q}
             +O\left(\frac{N}{p L^2}\right).
 \tag{5}
```

For a position $n$, let $I_d(n)$ indicate that $n$ meets the selected classes at every prime of $d$. On the class for $p$, majorize avoidance of $Q$ by $`(\sum_{d\in\mathcal D}\lambda_d I_d(n))^2`$, with $\lambda_1=1$. Counting the simultaneous congruences gives the upper bound

```math
 \frac{N}{p}\sum_{d,e\in\mathcal D}\frac{\lambda_d\lambda_e}{[d,e]}
 +\left(\sum_{d\in\mathcal D}|\lambda_d|\right)^2 ,
```

where $[d,e]$ denotes the least common multiple. To track the remainder, diagonalize the quadratic form as $`\sum_{r\in\mathcal D}\varphi(r)u_r^2`$, where $`u_r=\sum_{r\mid d,\ d\in\mathcal D}\lambda_d/d`$. This uses $`\sum_{r\mid(d,e)}\varphi(r)=(d,e)`$. Put $`u_r=\mu(r)/(\varphi(r)G)`$, with $\mu$ the Möbius function. The set is closed under divisors, so inversion gives

```math
 \lambda_d=\frac{\mu(d)d}{G}
      \sum_{\substack{m\in\mathcal D\\d\mid m}}\frac1{\varphi(m)} .
```

In particular $\lambda_1=1$ and the form is $1/G$. Also, writing $\sigma$ for the divisor sum,

```math
 \sum_{d\in\mathcal D}|\lambda_d|
   =\frac1G\sum_{m\in\mathcal D}\frac{\sigma(m)}{\varphi(m)}
   \ll \frac{Y}{\log Y}.
 \tag{6}
```

Here are details for the last estimate. Write $`h(m)=\sigma(m)/\varphi(m)`$ on $\mathcal D$. Since $`\sigma(m)/m=\sum_{d\mid m}1/d`$,

```math
 \sum_{m\in\mathcal D}\frac{h(m)}m
 \le G\sum_{d\ge1}\frac{\mu^2(d)}{d\varphi(d)}\ll G .
```

Indeed in the inner sum for $m=dr$ the factors are coprime and $r$ belongs to $\mathcal D$. The last series converges by its Euler product. For $m\le\sqrt Y$ the unweighted sum of $h(m)$ is consequently $O(\sqrt Y G)$. For the rest use squarefreeness, multiplicativity on the allowed products, $h(q)\le3$ and Chebyshev's estimate to obtain

```math
 \sum_{m\in\mathcal D}h(m)\log m
 \le \sum_{r\in\mathcal D}h(r)
           \sum_{q\le Y/r}3\log q
 \ll YG .
```

This proves (6). Finally the earlier independently added classes multiply the count by $V_p/V_Q\le1$ in expectation. Since $`\log Y\ge L/4`$, the last two estimates give (5).

## 3. How an omitted prime improves the denominator

Let

```math
 M_0=\sum_{\substack{q\lt w\\q\notin\mathcal P}}\frac{\log q}{q}.
```

With independent indicators of probabilities $1/q$ on $Q$, the probability that the selected product is strictly below $Y$ equals $H_Q$. We prove the uniform bound

```math
 H_Q\ \ge\ V_p\log Y + c_1\,M_0/L - O(1/L)
 \tag{7}
```

with an absolute $c_1>0$. First use indicators at **all** primes $`q\lt p`$. Since $Y\le p$, the probability is

```math
 H_{\rm all}=V_p\sum_{d\lt Y}\frac{\mu^2(d)}{\varphi(d)}
             =V_p\big(\log Y+O(1)\big).
 \tag{8}
```

For the sum, convolve $n\mapsto1/n$ with the multiplicative function $b$ given by $`b(q)=1/(q(q-1))`$, $`b(q^2)=-b(q)`$ and $`b(q^j)=0`$ for $j>2$. This gives $`\mu^2(n)/\varphi(n)`$, while $`\sum b(n)=1`$ and $`\sum |b(n)|\log(2n)\lt\infty`$ by absolute convergence. The harmonic sum proves (8).

For each omitted prime below $p$, decrease its probability from $1/q$ to zero. To measure just part of the increase in (8), take probabilities $v/q$ for **all** these omitted primes with a common $`1/2\le v\le1`$, leaving the other probabilities at $1/q$. Write $s_q=(\log q)/L$ and $T$ for the sum of $s_q$ over the successes. Let $T^{(q)}$ omit the $q$ coordinate. By conditioning on each coordinate and differentiating the finite multilinear expression,

```math
 -\frac{d}{dv}\Pr_v(T\lt x)
   =\sum_{\substack{q\lt p\\ q\notin Q}}
     \frac1q\Pr_v\big(x-s_q\le T^{(q)}\lt x\big).
 \tag{9}
```

Every probability in the sum is at least $`c_2s_q`$ for an absolute $c_2>0$. To verify this, take $\beta=1/100$. The contribution $U$ to $T^{(q)}$ from primes at most $N^\beta$ has expectation at most $`\beta+O(1/L)`$ by Mertens' estimate for the logarithmically weighted prime sum. With probability at least $1/2$ it satisfies $U\le1/20$. Condition on any such outcome. Set $h=\min(s_q,1/20)$ and require exactly one success among the remaining primes, at a prime $\ell$ with

```math
 x-U-h\le \frac{\log\ell}{L}\lt x-U.
```

These exponents lie between $3/20$ and $t$, and the strict upper inequality excludes $p$. The product of the failure probabilities over the remaining primes is bounded below by a positive absolute constant by Mertens' product theorem. The sum of the odds over eligible $\ell\ne q$ is at least half their reciprocal sum. That sum is $`\gg h`$ uniformly, even at the shortest possible length. Indeed $`hL\ge\log2`$, so the interval of possible primes contains $`\lfloor hL/\log 2\rfloor`$ disjoint half-open dyadic intervals, each contributing $`\gg1/L`$ by the prime number theorem. Removing $q$ if it lies there costs at most $`N^{-3/20}`$. Finally $`s_q\le1/2`$, so $`h\ge s_q/10`$. This proves the probability bound.

Integrate (9) from $1/2$ to 1 and use monotonicity for the remaining decrease to zero. Keeping only $`q\lt w`$ yields (7). The extra independent classes in section 1 serve a separate purpose from the random product here. The latter is an exact expression for the Selberg denominator.

## 4. Summation

Since $`V_p\asymp1/L`$ and $`x\in[1/4,1/3]`$, the term $V_p\log Y$ is bounded above and below by positive constants. The quantity $M_0/L$ is bounded. Taking reciprocals in (7), or using $`1/a-1/b=(b-a)/(ab)`$ and $H_Q\le1$, gives from (5)

```math
 D_p\le\frac{N}{pL}
  \left(\frac{2}{1-t}-c_3\,\frac{M_0}{L}+O(1/L)\right)
```

for each selected $p$. For each missing $p$ in this range (4) saves at least one in the main coefficient since $`2/(1-t)\ge3`$. Shrinking the absolute constant, both bounds imply

```math
 D_p\le\frac{N}{pL}
  \left(\frac{2}{1-t}
  -c_4\left(\frac{M_0}{L}+\mathbf1_{p\notin\mathcal P}\right)
  +O(1/L)\right).
 \tag{10}
```

By partial summation of Mertens' prime reciprocal estimate,

```math
 \sum_{w\le p\le\sqrt N}\frac{2}{(1-t)p}
   =\int_{1/3}^{1/2}\frac{2\,du}{u(1-u)}
       +O(1/L)
   =2\log2+O(1/L).
```

The reciprocal sum on the same range tends to $\log(3/2)>0$. The sum over just the missing primes there is at least $`2(M-M_0)/L`$. Thus (3) minus the sum of (10) gives $`B_{\rm end}\ge (N/L^2)(c_5M-C_5)`$. Substitution in (2), with separate absolute constants for the positive and negative terms, proves (1).
