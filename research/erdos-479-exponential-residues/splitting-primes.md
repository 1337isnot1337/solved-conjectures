# Forcing the new prime to split in a prescribed cyclotomic field

In a one-prime extension of an exact solution $`m`$, the new prime must be one modulo $`\mathrm{ord}_m(k)`$ when $`m`$ is odd. The [two-exponent construction](two-exponents.md) controls the product of the new prime and a future cofactor. The following argument controls the residue of the **new prime itself** at the cost of a precisely specified root of unity in its equation.

Let $`B=2^m`$ with $`m\ge1`$, and let $`k`$ have an odd prime divisor. Fix integers $`H,W\ge1`$ and a reduced class $`r\bmod W`$. Infinitely many primes $`p\equiv1\pmod H`$ admit a signed prime exponent $`u\equiv r\pmod W`$ with
```math
\gcd(u,p-1)=1,\qquad \mathrm{ord}_p(B^u/k)=H.
```
The primes can avoid any prescribed finite set. Consequently $`B^H`$ and $`k^H`$ generate exactly the same subgroup modulo each of these primes and the exponent $`u`$ gives a unit logarithm between them. When $`H>1`$ the local discrepancy has order exactly $`H`$.

**Proof.** Use the homogeneous cyclotomic polynomial $`F(X,Y)=\prod_{\zeta}(X-\zeta Y)`$ over the primitive $`H`$-th roots of unity, of degree $`f=\varphi(H)`$. Its leading coefficient is one and its last coefficient is a sign. For every complex unit $`\zeta`$,
```math
|1-kB\zeta|^2-|B-k\zeta|^2=(B^2-1)(k^2-1)>0.
```
Multiplying the strict inequalities gives $`|F(1,kB)|>|F(B,k)|`$. All evaluations below are nonzero since $`k`$ has an odd prime divisor.

Enlarge the finite avoidance set $`S`$ to contain the prime divisors of $`2kHW`$. Take a prime $`q_0\equiv r\pmod W`$ above all of $`S`$. At the odd primes in $`S`$ freeze the valuations of $`F(B^{q_0},k)`$. Explicitly, if the valuation at $`s`$ is $`e_s`$, an exponent $`u\equiv q_0\pmod{s^{e_s}(s-1)}`$ gives the same valuation because $`B`$ is invertible modulo $`s^{e_s+1}`$. This also holds for negative exponents as a rational congruence. Combine these conditions with $`u\equiv q_0\pmod W`$. The class and its negative are reduced because all prime factors of the modulus are smaller than $`q_0`$. Let $`J=\prod_{s\in S,\ s>2}s^{e_s}`$.

Use Dirichlet to take large positive primes $`q`$ in the combined class and $`q'`$ in its negative. For $`u=q`$ use $`U=|F(B^q,k)|`$. For $`u=-q'`$ clear a power of $`B`$ and use $`V=|F(1,kB^{q'})|`$. Their full $`S`$-parts are $`2^{v_2(k)f}J`$ and $`J`$, respectively. For the first assertion divide the arguments of $`F(B^q,k)`$ by $`2^{v_2(k)}`$ and use its last coefficient, once $`q`$ is large. The second polynomial is odd.

Every prime $`p`$ outside $`S`$ dividing either value has $`B^u/k`$ of order exactly $`H`$ modulo $`p`$, by the cyclotomic factorization in characteristic prime to $`H`$. In particular $`p\equiv1\pmod H`$. If all such primes of $`U`$ were one modulo $`q`$, then Fermat would give $`F(B,k)\equiv\pm 2^{v_2(k)f}J\pmod q`$. The analogous failure for $`V`$ gives $`F(1,kB)\equiv\pm J\pmod{q'}`$. Along unbounded primes in both directions these congruences would imply the absolute equalities
```math
|F(B,k)|=2^{v_2(k)f}J,\qquad |F(1,kB)|=J.
```
They contradict the strict inequality above. Hence at least one direction supplies a $`p`$ outside $`S`$ with $`|u|\nmid p-1`$. As $`|u|`$ is prime, the stated coprimality follows. Raising to $`H`$ gives $`(B^H)^u=k^H`$ modulo $`p`$. Finite avoidance proves infinitude.

**Application to an exact odd seed.** Suppose $`m\mid2^m-k`$ and $`H`$ is a multiple of $`\mathrm{ord}_m(k)`$, with order one allowed at $`m=1`$. Put $`W=H`$, $`r=1`$. Then $`m\mid 2^{mp}-k`$ for the new prime $`p`$ itself. Also $`m\mid2^{mpu}-k`$ since $`pu\equiv1\pmod H`$, interpreting a negative exponent in the unit group. At $`p`$, Fermat gives $`\mathrm{ord}_p(2^{mpu}/k)=H`$. Thus one can force the split progression and generate unit logarithms after taking $`H`$-th powers. Removing the root of unity while keeping the splitting requirement, and solving the condition at a positive final cofactor, are further requirements for exact closure.

## Positive prime exponents throughout

In fact the exponents can all be **positive**. Given any finite avoidance set $`S`$ and any multiplicity $`j`$, there is a reduced progression of positive exponents $`q\equiv r\pmod W`$ in which every sufficiently large prime $`q`$ has at least $`j`$ distinct primes $`p`$ outside $`S`$ with the stated exact discrepancy order and $`q\nmid p-1`$. One can require $`j-1`$ of them to be fixed primes from the construction.

First apply the signed theorem to obtain a prime $`p_0>|F(B,k)|`$ outside $`S`$ with a signed witness $`u_0`$. The class $`q_0\equiv u_0\pmod{\mathrm{lcm}(W,p_0-1)}`$ is reduced. It contains arbitrarily large positive primes by Dirichlet. Choose one above every prime in the enlarged avoidance set $`S\cup\{p_0\}`$, which also includes all primes dividing $`2kHW`$. Then $`p_0\mid F(B^{q_0},k)`$. Run the valuation-freezing step of the proof with this new set. Its frozen odd product $`J`$ is divisible by $`p_0`$, hence strictly exceeds $`|F(B,k)|`$. For every sufficiently large positive prime $`q`$ in the frozen class, the congruence $`F(B,k)\equiv\pm2^{v_2(k)f}J\pmod q`$ is impossible. Thus some further prime $`p`$ dividing $`F(B^q,k)`$ outside the enlarged set has $`q\nmid p-1`$. The already frozen prime $`p_0`$ is also a witness once $`q>p_0`$.

To increase the multiplicity, take one such $`q`$ and a new witness $`p`$. Refine the existing progression by imposing the residue of $`q`$ modulo $`p-1`$. The intersection remains reduced since $`q`$ is coprime to both moduli. Choose a new auxiliary prime in it above every prime to be frozen, adjoin $`p`$ to the avoidance set, and repeat. The new frozen product still contains $`p_0`$. This preserves each previously adjoined witness and supplies one more outside the list for every sufficiently large prime in the resulting progression. Finite avoidance also gives infinitely many possible $`p`$ with positive witnesses, on varying the progression.

In particular, at $`H=1`$, the integer $`B^q-k`$ can have arbitrarily many distinct prime factors $`p`$ simultaneously satisfying $`q\nmid p-1`$, with $`q`$ running over positive primes in any initially prescribed reduced class. For the original congruence at $`m=1`$ these give actual pairs $`p\mid 2^{pq}-k`$. The reverse condition at $`q`$ remains to be established.
