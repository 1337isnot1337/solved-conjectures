# A cubic-residue obstruction for every scaling ratio

Erdős #313 | Erdős dot 1 | 2026-12-05 UTC | Partial, not a resolution

Use the [valuation test](four-prime-scaling-valuation-test.md) for nonconstant balanced denominators. For $u=m/n$ reduced, set $P=m+n$, $J=mn$, $G=Jdg=kb^2$ with $k$ squarefree, and $U=P^2J^2d$. The quadratic integer $V$ satisfies
```math
[V(V-PG)(V-nG)]^2=-U^2G^3.
```
Write $`\mathop{\mathrm{Tr}}(V)=kb\lambda`$ and $`(4\mathop{\mathrm{Norm}}(V)-\mathop{\mathrm{Tr}}(V)^2)/G=c^2`$ with $\lambda,c$ integers and $c>0$.

**Uniform obstruction.** For every odd prime $p\ne3$ with $p\mid G$ and $p\nmid U$, the unit $U$ must be a cube modulo $p$. In particular, for each prime $p\equiv1\bmod3$ dividing $G$ and not $PJ$, any such gap $d$ is either divisible by $p$ or lies in a single coset of the nonzero cubes modulo $p$.

To prove this, take $\theta^2=-k$, so $V/b=(k\lambda+c\theta)/2$ after choosing the root. Put
```math
\lambda_0=\lambda,\quad \lambda_1=\lambda-2P b,\quad
\lambda_2=\lambda-2n b.
```
Dividing the identity before squaring by $b^3$ gives
```math
\prod_{i=0}^2(k\lambda_i+c\theta)=\pm8 U k\theta.
```
Real and imaginary coefficients, with the common factors removed, give the exact integer identities
```math
k\lambda_0\lambda_1\lambda_2=c^2(\lambda_0+\lambda_1+\lambda_2),\qquad
c\bigl(k(\lambda_0\lambda_1+\lambda_0\lambda_2+\lambda_1\lambda_2)-c^2\bigr)=\pm8U.
```
If $p\mid k$, the second identity immediately shows that $U$ is a cube modulo $p$. Otherwise $p\mid b$; let $e=v_p(b)$. All $\lambda_i$ equal $\lambda$ modulo $p^e$, so
```math
\lambda(k\lambda^2-3c^2)\equiv0\pmod{p^e},\qquad
c(3k\lambda^2-c^2)\equiv\pm8U\pmod{p^e}.
```
Here $c$ is a unit, and because $p\ne3$ the two factors of the first product cannot both be divisible by $p$. Thus either $\lambda\equiv0$ or $k\lambda^2\equiv3c^2$ modulo $p^e$. In the first case $c^3\equiv\pm8U$; in the second $c^3\equiv\pm U$, with signs immaterial for cubes. In fact this proves the cube condition modulo $p^e$ and the two alternatives for the trace. In particular if $3k$ is a nonsquare modulo $p$, only the trace-zero alternative remains.

For fixed $G$ and ratio, CRT combines the stated restrictions on $d$. For each $p\equiv1\bmod3$ dividing $G$ but not $PJ$, at most $(p+2)/3$ classes modulo $p$ survive, including the class $d\equiv0$. If $d$ is restricted to be coprime to their product, at most a fraction $3^{-r}$ of the unit classes survive, where $r$ is the number of these primes.

**Exact filtering check.** For ratio $m/n=2$, $U=36d$, and the necessary size condition is $G>2d^2$. Among the 466,410 pairs with $1\le G\le10,000$ and $1\le d$ satisfying this size condition, the new cube test rejects 198,027 before any trace search. This check deliberately does not impose the other trace or size conditions. The first excluded pair is $(G,d)=(13,1)$: $36\equiv10\bmod13$ is not a cube. Reproduction:

~~~python
from math import isqrt

primes = [p for p in range(7, 10001, 6)
          if all(p % j for j in range(2, isqrt(p)+1))]
prime_divisors = [[] for _ in range(10001)]
for p in primes:
    for G in range(p, 10001, p):
        prime_divisors[G].append(p)
pairs = rejected = 0
for G in range(1, 10001):
    for d in range(1, isqrt((G-1)//2)+1):
        pairs += 1
        rejected += any(d % p and pow(36*d, (p-1)//3, p) != 1
                        for p in prime_divisors[G])
print(pairs, rejected)
~~~

The congruence is uniform in the scaling ratio, but it does not give a uniform upper bound for the ratio, and it does not exclude parameters with no eligible prime factor of $G$. The unrestricted infinitude problem remains open.
