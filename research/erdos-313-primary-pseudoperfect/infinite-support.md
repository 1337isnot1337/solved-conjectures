# An infinite prime support with no finite solution inside it

The finite equation on a set of primes with product $n$ requires $A(n)=1$, where $A(n)=n(1-\sum_{p\mid n}1/p)$. The construction below tests whether one can force a finite solution by passing to a limit in the real equation and in all its local congruences.

**Proposition.** In any reduced residue class modulo any positive integer $m$, and above any fixed lower bound, there is an infinite increasing sequence of primes $p_i$ with all the following properties. Let $D_k=p_1\cdots p_k$.

1. The series $\sum_i 1/p_i$ equals one.
2. For each $p_i$, the product $D_k/p_i$ is eventually constant modulo $p_i$, with value $-1$. This holds along all sufficiently late individual prefixes.
3. No finite nonempty subset of the sequence is the prime support of a primary pseudoperfect number.

For every fixed $0<\eta<25/372$ the sequence can be chosen with infinitely many prefixes $N$ satisfying

```math
0\lt A(N)/N\lt N^{-\eta},\qquad
\gcd(N,A(N)-1)=N/P^+(N).
```

In particular one obtains countably many pairwise disjoint examples by using the classes $1+2^k$ modulo $2^{k+1}$ for $k\ge1$.

## Why an exact subset would have to be a prefix

Suppose an infinite set of distinct primes has reciprocal sum one. If a finite subset with product $n$ solves the primary pseudoperfect equation, the sum of reciprocals of all omitted primes is exactly $1/n$. There are infinitely many omitted primes, so each omitted prime exceeds $n$. Since every included prime is at most $n$, the subset is an initial segment. It suffices to prevent $A(D_k)=1$ along the increasing ordering.

## Preserving an obstruction until the next prime replaces it

Fix the reduced class $c$ modulo $m$. Start at a prime $p>2$ of this class above the lower bound. Its residual $A(p)=p-1$ differs from one modulo $p$. At the start of every stage we have a product $P$ with positive deficit and a prime $s\mid P$ at which $A(P)$ differs from one. Every other factor of $P$ already satisfies the congruence.

Append increasing primes $v$ in the simultaneous class

```math
 v\equiv1\pmod P,\qquad v\equiv c\pmod m .
```

Since each factor of $P$ belongs to the reduced class, $P$ is coprime to $m$. The class for $v$ is reduced. At an intermediate prefix $D$ the next residual is $vA(D)-D$. It stays equal to $A(P)$ modulo $P$, which preserves the obstruction at $s$.

We can make the normalized deficit $\delta(D)=A(D)/D$ small and still positive in this progression. Fix $7/12<\theta<1$ with $\eta<(1-\theta)/(1+26/5)$. For the fixed stage modulus $Pm$, every sufficiently large $x$ has a prime of the desired class strictly between $x$ and $x+O(x^\theta)$. This is the fixed-modulus consequence in §1.2 of Thorner and Zaman, with an exponent strictly between $7/12$ and $\theta$ to absorb logarithms. [Thorner–Zaman](https://arxiv.org/pdf/2108.10878#page=3)

First inspect the primes of this class beyond both the preceding prime and an arbitrarily large threshold for that estimate. Append them in order up to, but excluding, the first prime whose addition would make the deficit nonpositive. Such a prime exists by divergence of the reciprocal sum in a reduced progression. The reciprocal deficit $x=1/\delta(D)$ now exceeds the last prime used and is at least the threshold. Repeatedly take the least prime of the class strictly greater than $x$. After this step $1/\delta(Dv)=xv/(v-x)$ exceeds $v$ once $v<2x$, so all appended primes increase. As in the preceding construction, $t=\log x$ grows at each step to at least $(2-\theta)t-O(1)$, while $\log D$ increases by $t+o(1)$. Summing gives

```math
 \log D\le\left(\frac1{1-\theta}+o(1)\right)t
```

at arbitrarily late stopping points within this stage. The constants may depend on $P$ and $m$. [Details of the telescoping estimate](one-exception.md)

For such a stopping point take a final prime $q$ satisfying

```math
 qA(D)\equiv1\pmod D,\qquad q\equiv c\pmod m,\qquad 2D\lt q\ll_m D^{26/5}.
```

Indeed $A(D)$ is coprime to $D$ by reduction modulo its prime factors. CRT gives a reduced class modulo $K=Dm$. Among the representatives in $(2K,6K)$ choose an odd one and refine to its class modulo $8K$. The least prime in that class is greater than $2K$, and Xylouris's Linnik bound gives the asserted upper bound. [Xylouris](https://arxiv.org/abs/0906.2749)

At the new prefix $N=Dq$, the residual $qA(D)-D$ exceeds $D$ and is one modulo $D$. Modulo $q$ it equals $-D$, distinct from one since $q>2D$. Thus $q$ is the unique exceptional prime. For all primes of the preceding $P$ except $s$ the final $q$ also preserves their congruences. The obstruction at $s$ has now been repaired. Every prime included by this stage is permanently correct from at latest the end of the next stage, by iterating the preservation argument. Finally $A(D_k)\equiv-D_k/p_i\pmod{p_i}$ whenever $k\ge i$. This gives the claimed eventual value of the products.

Choose the stopping point late enough that $\log N\le(1+26/5)\log D+O_m(1)$ and $0<\delta(N)<e^{-t}$ give $\delta(N)<N^{-\eta}$. Repeat from this whole $N$. Positivity and monotonicity of the deficits, together with their convergence to zero at the selected prefixes, give the full reciprocal sum. Every prefix has a defective prime. The initial-segment observation excludes every finite subset.

The construction rules out a compactness argument from these particular real and local conditions alone. It leaves open whether a different prime set produces infinitely many finite solutions to Erdős problem 313. [Full question and sources](README.md)
