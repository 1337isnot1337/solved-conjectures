# Genuine solution clusters in every prescribed residue progression

For every integer $`b`$, modulus $`W\ge1`$, positive integer $`h`$, real $`T>0`$ and choice of sign, infinitely many $`k\equiv b\pmod W`$ of that sign have at least $`h`$ distinct solutions $`n`$ in a single interval of bounded width above $`T|k|`$. More precisely, all these solutions satisfy $`n=\rho |k|+O(1)`$ for one fixed $`\rho>\max(T,1)`$. For each sufficiently large $`X`$, the number of such $`k`$ with $`|k|\le X`$ is $`\gg X/(\log X)^R`$ with $`R`$ depending only on $`h`$. Thus we can discard zero and all signed powers of two. The constants in the slope, width and lower bound can depend on the progression. We prove this by adapting the [fixed-forms prime-cluster argument](clustered-solutions.md).

Write $`\sigma\in\{1,-1\}`$ for the desired sign. Choose an odd prime $`p>W+3`$ with $`p\equiv-1\pmod{4W}`$. Put $`e=v_p(2^{p-1}-1)`$. By Dirichlet choose a prime $`c>\max(3,Wp^e\max(T,1))`$ with
```math
c\equiv-1\pmod{4Wp(p-1)}.
```
In particular the pairwise gcds among $`W,p-1,c-1`$ divide two, and both $`p`$ and $`c`$ are coprime to $`W(p-1)(c-1)`$.

Let $`R`$ be sufficiently large for $`h`$ prime hits by Maynard. Choose $`R`$ distinct nonnegative $`a_i`$ with $`p^{a_i}\equiv1\pmod{c-1}`$ such that all $`2^{m_i}`$, $`m_i=cp^{a_i}`$, are congruent modulo $`W^2(c-1)(p-1)`$. There are infinitely many multiples of the order of $`p`$ modulo $`c-1`$, and then an infinite constant subsequence modulo the fixed modulus by pigeonhole. Use $`m_0`$ to denote any one of these $`m_i`$ and put
```math
D=\gcd(W,b-2^{m_0}),\qquad \rho=c/(Dp^e).
```
We will use prime factors $`q_i=\sigma(k-2^{m_i})/(Dp^{a_i+e})`$. At every prime hit this gives $`m_iq_i=\rho(|k|-\sigma 2^{m_i})`$, with fixed distinct offsets, as soon as $`k`$ has the desired sign.

**A common progression for the linear forms.** Set $`k=2^{m_0}+\sigma Dz`$. Start with the congruences
```math
\begin{aligned}
z&\equiv \sigma(b-2^{m_0})/D &&\pmod{W/D},\\
z&\equiv 1 &&\pmod{p-1},\\
z&\equiv -p^e &&\pmod{c-1}.
\end{aligned}
```
All are reduced classes, and their moduli have pairwise gcd dividing two, so they agree at every intersection. For each prime of $`W`$ missing from $`W/D`$, require $`z`$ to be a unit there. If it already divides either other modulus its class is already a unit, and otherwise we can impose $`z\equiv1`$ at that prime. This ensures $`k\equiv b\pmod W`$ and makes $`z`$ coprime to all of $`W`$.

Modulo $`c`$, require $`k\equiv2^{-1}`$. This is compatible since $`c`$ is new and $`D`$ is invertible. For each $`i`$, $`m_i\equiv1\pmod{c-1}`$, hence $`2^{m_i}\equiv2\pmod c`$, distinct from $`2^{-1}`$ because $`c>3`$.

At $`p`$, choose $`A>\max_i a_i`$ and require $`k\equiv2^{cp^A}\pmod{p^{A+e}}`$. This is another independent congruence on $`z`$. For each $`i`$, one has
```math
v_p(2^{cp^A}-2^{cp^{a_i}})=e+a_i.
```
Indeed, in the difference of exponents $`cp^{a_i}(p^{A-a_i}-1)`$ the last factor is divisible by $`p-1`$ and prime to $`p`$. Apply lifting the exponent to $`2^{p-1}`$ and $`1`$. Thus each $`q_i`$ is integral and prime to $`p`$.

The common congruence of the $`2^{m_i}`$ modulo $`W^2(c-1)(p-1)`$ implies that $`\sigma(k-2^{m_i})/D`$ is congruent to $`z`$ modulo $`W(c-1)(p-1)`$. After dividing by $`p^{a_i+e}`$, all $`q_i`$ are units at the primes dividing $`W`$ (use the prime-by-prime statement, since $`p`$ is coprime to $`W`$). Also
```math
q_i\equiv1\pmod{p-1},\qquad q_i\equiv-1\pmod{c-1}.
```
Here $`p^{a_i+e}\equiv p^e\pmod{c-1}`$. At $`c`$ the nonzero numerator ensures each $`q_i`$ is a unit. For any remaining prime $`\ell\le R`$ impose $`k\equiv0\pmod\ell`$; its numerator is then nonzero modulo $`\ell`$. All imposed progressions are compatible. Passing to a subprogression of $`z`$ if necessary, the $`q_i`$ are integral linear forms in an increasing parameter, with positive slopes as $`\sigma k`$ grows. The step can be taken to have only the primes already discussed. At every prime of the step all forms are units. At every other prime each form rules out one residue class and that prime exceeds $`R`$. The forms have distinct roots in the variable $`k`$.

**Verification at a prime hit.** For a sufficiently large prime $`q_i`$, put $`n_i=m_i q_i`$. Modulo $`q_i`$, Fermat gives $`2^{n_i}\equiv2^{m_i}\equiv k`$. Modulo $`c`$, the exponent is $`-1`$ modulo $`c-1`$, as required. Modulo $`p^{a_i}`$ one has $`2^{m_iq_i}\equiv2^{m_i}`$, since $`p-1`$ divides $`q_i-1`$ and $`p^{a_i}`$ divides $`m_i`$; this equals $`k`$ by construction. The case $`a_i=0`$ imposes no condition there. The factors are coprime, so these are genuine solutions $`n_i\mid 2^{n_i}-k`$. Applying the fixed-forms theorem and the affine formula for $`n_i`$ gives the claim.

The prescribed progression can contain a chosen fixed residue to arbitrarily high precision. Neither the threshold for prime hits nor the interval width is uniform in the modulus $`W`$. This proof gives no way to select the particular integer $`b`$ itself as a prime hit.
