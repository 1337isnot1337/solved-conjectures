# A restricted little-o bound from quadratic congruences

**Partial result for [Erdős 1060](https://www.erdosproblems.com/1060), [issue 1560](https://github.com/1337isnot1337/solved-conjectures/issues/1560).** This note records the worker 05 number theory argument of 12 December 2026. See the [earlier uniform estimate](README.md) and its [source ledger](SOURCES.md). This is a team-checked research argument with no independent review or priority claim.

Let $L=\log N$, $T=L/\log L$, and let $f(N)$ count positive integers $k$ with $`k\sigma(k)=N`$, where $\sigma$ sums the positive divisors. Consider any sequence $N\to\infty$ along which, for a fixed $C>0$, all but $o(T)$ distinct prime divisors $p$ of $N$ satisfy

```math
p\le CL,\qquad v_p(N)\le 3.
```

Then $\log\max(1,f(N))=o(T)$. The exceptional primes can have arbitrary exponents. This leaves the unrestricted question and the stronger polylogarithmic question unresolved.

## Upward divisibility

For either polynomial $F(X)=X^2+X+1$ or $F(X)=X^2+1$, the number of prime pairs $`p\lt q\le Y`$ with $q\mid F(p)$ is $o(\pi(Y))$, where $\pi$ counts primes.

We use the negative-discriminant theorem of Duke, Friedlander and Iwaniec, *Equidistribution of roots of a quadratic congruence to prime moduli* (1995), also discussed in [Ngo, §1](https://arxiv.org/abs/2107.13301). For a fixed irreducible integral quadratic of negative discriminant, the fractions $x/q$ from its roots $0\le x\lt q$ modulo primes $q\le Y$ are equidistributed in the unit interval, counting every root. We use this as an external theorem.

Write $R(Y)$ for the total number of these roots for $F$. For each fixed positive integer $m$, count roots whose representative is divisible by $m$. They correspond exactly to roots of $F(mX)$ with $0\le x/q\lt 1/m$, via the representative $mx$. This quadratic is primitive, irreducible and has negative discriminant. Its total root count differs from $R(Y)$ by $O_m(1)$ because multiplication by $m$ permutes the residues except at primes dividing $m$. Equidistribution and $R(Y)\le 2\pi(Y)$ therefore give

```math
\#\{(q,r): q\le Y\text{ prime},\ 0\le r\lt q,\ q\mid F(r),\ m\mid r\}
=R(Y)/m+o_m(\pi(Y)).
```

Fix $z$ and apply inclusion-exclusion over the primes up to $z$. The number of representatives coprime to their product is

```math
R(Y)\prod_{\ell\le z,\ \ell\text{ prime}}(1-1/\ell)+o_z(\pi(Y)).
```

The prime representatives omitted by this sieve contribute only $O_z(1)$ pairs, since for each fixed $p$ the positive integer $F(p)$ has finitely many prime divisors. Divide by $\pi(Y)$, take the upper limit and then send $z$ to infinity. The product tends to zero by divergence of the sum of reciprocal primes. No uniform equidistribution estimate in $m$ is required.

## Decoding the exponents

Start with the exceptional primes and add all prime divisors of $N$ below $\sqrt L$ and the prime 2. Among the remaining primes, also set aside every smaller endpoint $p$ of a pair from the preceding lemma with $Y=CL$ for either polynomial. The resulting set $S$ has size $o(T)$ by the prime number theorem.

There are only $\exp(o(T))$ choices for the exponents of $k$ at $S$, since $k\mid N$. Indeed the primes below $\sqrt L$ contribute at most $\sqrt L\log(1+L/\log 2)=o(T)$ to the logarithm of the number of choices. For the $s$ other primes of $S$, their valuations in $N$ sum to at most $2T$. By concavity their contribution is at most $s\log(1+2T/s)=o(T)$, interpreted as zero for $s=0$.

Fix these exponents. Read the other primes $q$ in decreasing order. Writing $a_p=v_p(k)$, the equation

```math
v_q(N)=a_q+\sum_{p\mid N,\ p\ne q}v_q(\sigma(p^{a_p}))
```

determines $a_q$ uniquely. Indeed $q$ never divides $\sigma(q^{a_q})$. For a smaller prime $p$ still to be read, $a_p\le3$ and the possible divisor sums are

```math
1,\quad p+1,\quad p^2+p+1,\quad (p+1)(p^2+1).
```

An odd $p$ has no prime divisor of $p+1$ larger than $p$, and the two quadratic factors cannot contribute by the choice of $S$. Thus every term that could contribute is already known. Each choice on $S$ admits at most one solution, proving the bound.
