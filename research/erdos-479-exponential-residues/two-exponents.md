# Every admissible core branches, with a prescribed exponent class

Let $`k`$ have an odd prime divisor. Let $`m`$ be odd, squarefree and admissible, or take $`m=1`$ with natural period $`L=1`$. Put $`B=2^m`$. Fix any multiple $`H`$ of $`L`$ and any unit class $`r\bmod H`$ satisfying the old congruence $`B^r\equiv k\pmod m`$ (vacuous at one).

**Theorem.** There are infinitely many primes $`p`$ outside any specified finite avoidance set, and for each such $`p`$ there is a reduced class of prime cofactors $`t`$ for which
```math
mp\mid 2^{mpt}-k,\qquad pt\equiv r\pmod H.
```
The new cofactor class has modulus $`\mathrm{lcm}(H,\mathrm{ord}_p(B))`$. It refines the natural admissible class at $`mp`$, so the theorem iterates at every node, without a lower size threshold. In particular, for every reduced residue $`r\bmod W`$, any fixed $`k`$ above and any $`h\ge1`$, there are squarefree $`n\equiv r\pmod W`$ with $`h+1`$ distinct primes, all larger than any given bound, such that all but possibly the last prime divide $`2^n-k`$. Starting from one uses $`H=W`$. At each extension the refined class ensures that the product of all the subsequent cofactors remains in the original class.

**The two factorizations.** Enlarge the finite set $`S`$ of primes to contain every prime dividing $`2kmH`$. Choose a prime $`q_0\equiv r\pmod H`$ larger than all of $`S`$ with $`B^{q_0}>k`$. For each odd $`s\in S`$ not dividing $`k`$, put $`e_s=v_s(B^{q_0}-k)`$. To freeze the valuation, impose on an integer exponent $`u`$ the congruence $`u\equiv q_0\pmod{s^{e_s}(s-1)}`$. The base $`B`$ is a unit at $`s`$, so Euler's theorem gives the same reduction modulo $`s^{e_s+1}`$ even when $`u`$ is negative. At odd $`s\mid k`$ the valuation is always zero. Combine all these conditions with $`u\equiv q_0\pmod H`$. Every prime divisor of the combined modulus is below $`q_0`$, so both the resulting class and its negative are reduced.

Let $`q`$ run through large positive primes in the class and $`q'`$ through large positive primes in its negative. Dirichlet supplies infinitely many of both. Put $`J=\prod s^{e_s}`$ over the odd primes where the valuations were frozen, and $`v=v_2(k)`$. The positive integers
```math
U=B^q-k,\qquad V=|1-k B^{q'}|
```
have exactly the same odd $`S`$-part $`J`$. For $`V`$, clear the denominator of $`B^{-q'}-k`$; the clearing factor is a power of two. The full $`S`$-parts are $`2^vJ`$ for $`U`$ and $`J`$ for $`V`$.

If every prime factor outside $`S`$ of $`U`$ were $`1`$ modulo $`q`$, Fermat would give $`B-k\equiv2^vJ\pmod q`$. If every prime factor outside $`S`$ of $`V`$ were $`1`$ modulo $`q'`$, it would give $`|k|B-\mathrm{sgn}(k)\equiv J\pmod{q'}`$. For all sufficiently large test primes, the corresponding congruence requires equality of the fixed integers. But the two equalities together would give
```math
B-k=2^v\bigl(|k|B-\mathrm{sgn}(k)\bigr).
```
This is impossible. For positive $`k\ge3`$ the right side exceeds $`B`$ and the left side is smaller. For $`k=-K`$ with $`K\ge3`$, already $`KB+1>B+K`$ since $`(K-1)(B-1)>0`$.

Thus one of the two directions supplies a prime $`p\notin S`$ and an exponent $`u=q`$ or $`u=-q'`$ such that $`B^u\equiv k\pmod p`$, $`u\equiv r\pmod H`$, and $`|u|\nmid p-1`$. With $`d=\mathrm{ord}_p(B)`$, we have $`\gcd(u,d)=1`$. Combine
```math
t\equiv p^{-1}r\pmod H,\qquad t\equiv u\pmod d .
```
The residues agree modulo $`\gcd(H,d)`$ because $`p\equiv1\pmod d`$. Both classes are reduced, hence so is their CRT class. The first congruence gives the old divisibility at $`m`$. At $`p`$, Fermat gives $`B^{pt}\equiv B^t\equiv B^u\equiv k`$. Since $`p\nmid m`$, the two local divisibilities combine. The order of $`2^{mp}`$ modulo $`mp`$ is $`\mathrm{lcm}(L,d)`$, as $`p\nmid L`$ and $`d\mid p-1`$. Finally, arbitrary finite avoidance proves infinitude of the possible $`p`$.

This proof uses the valuation-freezing method of [Schinzel and Wójcik](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/on-a-problem-in-elementary-number-theory/B6746EF6481F860FB7BFE838A293AF61) and [Pollack](https://www.pollack-math.net/SchinzelWojcik.pdf). Comparing both signs of the test exponent makes the method work with any previously accumulated reduced class. The [earlier large-order proof](prime-cofactor.md) remains a second route for large cores. The [quadratic obstruction](quadratic-obstruction.md) gives an explicit infinitely branching core with no solution among its multiples. Closing a branch still requires a prime in its terminal class dividing the fixed difference at that core.
