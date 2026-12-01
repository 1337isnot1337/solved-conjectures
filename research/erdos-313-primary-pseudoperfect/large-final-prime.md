# Counting solutions with a large final prime

Let $I\subseteq[X,2X]$ have length $H\le X$, and let $B(I,Y)$ denote the number of primary pseudoperfect $n\in I$ with largest prime factor at least $Y$. Uniformly for $2\le Y\le\sqrt{2X}+1$, the following bound holds, with $K=1+\lceil\log(2X)/\log2\rceil$:

```math
 B(I,Y)\ll \frac{X}{Y^2}+\frac{\sqrt{KXH}}{Y^{3/2}} .
```

In particular, on $[X,2X]$, for each fixed $0<\varepsilon<1/6$ there are $O_\varepsilon(X^{1/2-3\varepsilon/2}\sqrt{\log X})$ solutions with largest prime exceeding $X^{1/3+\varepsilon}$. The full conjecture has no restriction on the largest prime.

## An additional congruence from the exact last step

Write $P=P^+(n)$ and $m=n/P$. With $A(m)=m-\sum_{p\mid m}m/p$, the exact last step says

```math
 a=A(m)=\frac{m+1}{P},\qquad n=\frac{m(m+1)}{a}.
```

Thus $a$ is positive and $m\equiv-1\pmod a$. Also $a\le 2X/Y^2+1/Y\ll X/Y^2$ in the stated range. For fixed $a$, different $n$ give different $m$ and conversely. As $n$ ranges over $I$, the possible $m$ belong to an interval of length $J\ll H\sqrt{a/X}$. Indeed $2m+1=\sqrt{1+4an}$ and the inverse function has derivative $a/(2m+1)$.

For each squarefree divisor $d$ of $m$, the residue of $m/d$ modulo $d$ is determined by $a$ and $d$. For $p\mid d$, reduction of $A(m)=a$ gives $(d/p)(m/d)\equiv-a\pmod p$. Also $m$ is coprime to $a$ since $a\mid m+1$. Combining the residue class modulo $d^2$ with $m\equiv-1\pmod a$ puts $m$ in one residue class modulo $a d^2$. This extra factor $a$ is available specifically because the prefix ends in an exact prime completion. The ordinary square-modulus argument for the full number is given in Yi Yu's interval estimate. [Yu](https://doi.org/10.5281/zenodo.24720979)

The divisors of $m$ have all successive ratios at most $K$. To check this, take an ordered prime prefix $b$ of $m$, and let $q$ be its next prime. The remaining reciprocals in the full solution $n$ include $1/P$ with $P\ge q$. They give $0<1-\sum_{p\mid b}1/p\le K/q$, including the last term $1/n$. The left side is an integer multiple of $1/b$. Hence $q\le Kb$. Inductively, the intervals $[r/K,r]$ with $r$ dividing the current prefix cover the interval from $1/K$ to that prefix, as adjoining $q$ gives an overlapping scaled copy. This applies all the way to $m$.

## Summing over the possible last numerators

For fixed $a$, the number of possible $m$ is $O(1+\sqrt{KJ/a})$. If $J<aK$, use the single class modulo $a$, giving $1+J/a\le1+\sqrt{KJ/a}$. Otherwise take $u=\sqrt{J/(aK)}\ge1$. At most $u$ positive integers are less than $u$. Every remaining eligible $m$ has a divisor $d$ in $[u,Ku]$ by the preceding cover. Summing the spacing bound over those divisors gives

```math
 u+O(Ku)+\frac{J}{a}\sum_{d\ge u}\frac1{d^2}
 \ll Ku+\frac{J}{au}\ll\sqrt{KJ/a}.
```

Set $U\asymp X/Y^2$ large enough to include every possible $a$. Using $J\ll H\sqrt{a/X}$ and $\sum_{a\le U}a^{-1/4}\ll U^{3/4}$ proves

```math
 B(I,Y)\ll U+\sqrt{KH}\,X^{-1/4}U^{3/4},
```

as asserted. For $Y=X^{1/3+\varepsilon}$ and $H=X$, the first term has exponent $1/3-2\varepsilon$, smaller than the exponent of the second term.

## Which supports escape this argument

A second exclusion of a region of possible prime sizes is immediate from the last-two-prime equation. For $n\in[X,2X]$ write its two largest primes as $P,Q$ and put $t=n/(PQ)$ and $b=A(t)$. Then $(bP-t)(bQ-t)=t^2+b$. For each fixed $t$ there are at most $\tau(t^2+b)$ pairs, as both factors are positive. Since $1\le b\le t$, the standard divisor bound gives $X^{o(1)}$ choices. Thus the number with $PQ\ge X^{1/2+\varepsilon}$ is at most $X^{1/2-\varepsilon+o(1)}$. The factorization is Wang's two-prime discriminant in product form, also obtained by multiplying out his port equation. [Wang, §§5 and 15](https://arxiv.org/abs/2605.21518)

Neither size condition holds automatically. Wang's nine-factor example has product $5998279018951962402$ and two largest primes $16879,10093$. It has $16879^3<n$ and $(16879\cdot10093)^2<n$. A proof about unrestricted supports still needs to handle this configuration of prime sizes. [Wang, §9](https://arxiv.org/abs/2605.21518)
