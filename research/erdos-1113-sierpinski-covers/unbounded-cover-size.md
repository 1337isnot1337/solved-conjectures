# No uniform bound on the number of covering primes

For every integer $K\ge1$ there are infinitely many Sierpiński numbers $m$ for which **every** finite prime cover, if one exists, has more than $K$ members. In fact there is an explicit arithmetic progression of fourth roots $u$ giving such $m=u^4$. In this progression any $K+1$ consecutive terms of the form $m2^{4t+2}+1$ are pairwise coprime, at every starting index $t\ge0$.

This leaves the quantifier in [Erdős #1113](https://www.erdosproblems.com/1113) open: the parameter here depends on $K$. The proof starts with the fourth-power progression of [Filaseta, Finch and Kozek, Theorem 10](https://people.math.sc.edu/filaseta/papers/SierpinskiEtCoPapNew.pdf), which develops the algebraic construction of [Izotov](https://www.mathstat.dal.ca/FQ/Scanned/33-3/izotov.pdf).

## Starting progression

Put $Q=2\cdot3\cdot5\cdot17\cdot97\cdot241\cdot257\cdot673$ and $u_0=44745755$. The cited theorem proves $u^4$ is Sierpiński for every positive $u\equiv u_0\pmod Q$. The designated primes $3,17,97,241,257,673$ divide $u^4 2^n+1$ on the respective single classes

```math
1\bmod 2,\quad 4\bmod8,\quad32\bmod48,\quad0\bmod24,\quad8\bmod16,\quad16\bmod48.
```

These are single classes because the displayed moduli are the orders of 2. None intersects $n=4t+2$. The other two primes in $Q$ never divide these terms: the terms are odd and $5\mid u$. The exponents $4t+2$ are covered algebraically by the identity $4x^4+1=(2x^2-2x+1)(2x^2+2x+1)$ for $x=u2^t>1$.

## Pairwise coprimality

Let $D_K$ be the product of the distinct primes outside $Q$ dividing some $16^j-1$ with $1\le j\le K$. Impose

```math
u\equiv u_0\pmod Q,\qquad u\equiv0\pmod{D_K}.
```

The Chinese remainder theorem gives a progression of solutions. Write $V_t=4u^4 16^t+1$. If $p$ divides both $V_t$ and $V_{t+j}$, it divides $16^jV_t-V_{t+j}=16^j-1$. For $1\le j\le K$ this puts $p$ either in $Q$, which was excluded, or in $D_K$, whereas $V_t=1$ modulo every prime of $D_K$. This proves the assertion. It also shows that **every** prime divisor of **every** $V_t$ has multiplicative order of 16 greater than $K$: otherwise $p\mid16^j-1$ for some $j\le K$.

Any covering set must provide different primes for $V_0,\ldots,V_K$. Moreover an individual prime of order $d$ divides at most one class of $t$ modulo $d$. Thus for a finite covering set the primes that meet this subsequence satisfy $\sum_p 1/\mathrm{ord}_p(16)\ge1$, with every summand strictly below $1/K$.

## Size of a witness and density within the parameters

One may take $u\le QD_K$, and

```math
\log D_K\le\sum_{j=1}^K \log(16^j-1)<2(\log2)K(K+1).
```

It follows that $\log m\le8(\log2)K(K+1)+4\log Q$. In particular, writing $c(m)$ for the minimum covering size and assigning infinity when there is no finite cover, the maximum of $c(m)$ over Sierpiński numbers $m\le X$ is at least $(1/\sqrt{8\log 2}-o(1))\sqrt{\log X}$. For fixed $K$ the fourth roots produced have positive natural density $1/(QD_K)$ among the positive integers.

Known individual large least-prime-factor computations for the Filaseta–Finch–Kozek and Izotov examples give evidence about those individual parameters. The CRT argument here uses a varying parameter and proves an unbounded minimum number of primes even when the covering primes may be arbitrarily large.
