# Second-digit phases with a smoothness constraint at another shift

**Scope.** A joint distribution from [Erdős #727](README.md) that includes configurations where the product of the marked primes exceeds the counting interval. It permits one shifted integer to be tested for smoothness and tests the second-digit carry phases at other shifts.

## Statement

Fix $`0<\alpha<1`$, a shift $`j_0`$, and shifts $`j_1,\ldots,j_r`$ each distinct from $`j_0`$. The other shifts may repeat. For distinct ordered primes $`\boldsymbol q=(q_1,\ldots,q_r)`$ in windows $`q_i\in(X^{a_i},X^{b_i}]`$, assume $`0<a_i<b_i`$ and

```math
\beta=\sum_i b_i\lt2\alpha/9.
```

Write $`R=\prod_i q_i`$. Fix intervals $`J_i\subseteq[0,1)`$. Call the tuple marked at $`n`$ when each $`q_i\mid n+j_i`$ and $`\{n/q_i^2\}\in J_i`$. Then the number of marked pairs $`(n,\boldsymbol q)`$ with $`X\leq n<2X`$ and $`P^+(n+j_0)\leq X^\alpha`$, divided by $`X`$, tends to

```math
\rho(1/\alpha)\prod_{i=1}^r |J_i|\log(b_i/a_i),
```

where $`\rho`$ is the Dickman function. The same argument gives joint equidistribution of these phases in the incidence count with one specified prime factor of $`n+j_0`$ above $`X^\alpha`$ in a fixed exponent window. For example, one may mark a prime of size $`X^{0.87}`$ to $`X^{0.89}`$ at the first site, and a prime of size $`X^{0.14}`$ to $`X^{0.16}`$ at the second site. (The exponent windows here and below are fixed.) Their product exceeds $`X`$, and the phase at the second prime is still uniform in the limiting incidence measure.

## Prime distribution input

We use [Baier–Zhao, (2.8)](https://arxiv.org/abs/math/0602116), the Bombieri–Vinogradov estimate for square moduli with a weight $`R`$ at modulus $`R^2`$. For any fixed $`\epsilon>0`$ and $`A>0`$ it says that

```math
\sum_{R\leq x^{2/9-\epsilon}} R
 \max_{(c,R)=1}\left|\psi(x;R^2,c)-\frac{x}{\varphi(R^2)}\right|
 \ll_{A,\epsilon} x(\log x)^{-A}.
```

As usual, $`\psi`$ counts prime powers with von Mangoldt weights. It can be replaced by the sum of logarithms of primes with an error $`O(x^{1/2}(\log x)^2\sum_{R\leq x^{2/9}}R)=O(x^{17/18}(\log x)^2)`$. Partial summation gives the corresponding weighted maximum bound for the prime counts on any interval $`(L,U]`$ with $`X^\alpha\leq L\leq U\ll X`$, for $`R\leq X^\beta`$, with error $`O_A(U(\log X)^{-A})`$ on summing the weighted discrepancies. In detail, apply the square-modulus estimate at both endpoints and inside the partial-summation integral. For every argument at least $`X^\alpha`$, the range $`R\leq X^\beta`$ is valid with a fixed positive power margin. The interval main term is $`\int_L^U dt/\log t`$ divided by $`\varphi(R^2)`$. This argument needs pointwise bounds at the integration arguments, and does not assume (2.8) includes a maximum over the endpoints.

## Factoring out one large prime

Take $`X`$ integral. For $`s\geq1`$, count choices of $`s`$ distinct prime divisors of $`n+j_0`$ above $`X^\alpha`$. The number $`s`$ is bounded in terms of $`\alpha`$. Write $`n+j_0=mp`$ where $`p`$ is the largest chosen prime and let $`S`$ be the set of the other $`s-1`$ chosen primes. For fixed $`m`$ and $`S`$, the possible $`p`$ lie in $`(L_{m,S},U_m]`$, where

```math
L_{m,S}=\max(X^\alpha,\max S,(X-1+j_0)/m),
\qquad U_m=(2X-1+j_0)/m.
```

Omit $`\max S`$ when $`S`$ is empty and discard empty intervals. The possible $`S`$ consist of primes above $`X^\alpha`$ dividing $`m`$, so their number is bounded for each $`m`$. For testing just one specified prime in an exponent window, intersect the interval with that window instead.

In a marked pair, $`(m,R)=1`$: for each $`i`$, if $`q_i\mid m`$, the condition $`q_i\mid mp+j_i-j_0`$ would force $`q_i\mid j_i-j_0`$, impossible for large $`X`$. Given $`(m,R)=1`$, the condition at $`q_i`$ fixes one nonzero class of $`p\bmod q_i`$. Its $`q_i`$ lifts modulo $`q_i^2`$ are reduced classes, and the values $`\{(mp-j_0)/q_i^2\}`$ range over a translated grid of spacing $`1/q_i`$. Thus $`q_i|J_i|+O(1)`$ lifts pass the phase condition. By the Chinese remainder theorem the tuple selects $`R\prod_i |J_i|+O(R\sum_i q_i^{-1})`$ reduced classes modulo $`R^2`$, at most $`R`$ in total.

Let $`T_{m,S}=\int_{L_{m,S}}^{U_m}dt/\log t`$. The prime distribution input and the multiplicity bound of at most $`r!`$ ordered tuples per integer $`R`$ allow replacing all prime counts for a fixed $`m,S`$ by their main terms, with summed error $`O_A(U_m(\log X)^{-A})`$. Summing over $`m,S`$ gives $`o(X)`$, since $`U_m\ll X/m`$ and the number of possible $`S`$ for each $`m`$ is bounded. The main term for a tuple with $`(m,R)=1`$ is

```math
\frac{T_{m,S}}R\left(\prod_i |J_i|+O\left(\sum_i q_i^{-1}\right)\right).
```

Removing the coprimality restriction in this expression costs $`o(X)`$. For each $`q_i`$, the sum of $`T_{m,S}`$ over $`q_i\mid m`$ is at most $`O(X/q_i)`$, by $`T_{m,S}\ll X/(m\log X)`$ and the uniformly bounded number of $`S`$. Sum this error with the weight $`1/R`$, using $`\min q_i\to\infty`$ and $`\sum_{\boldsymbol q}1/R=O(1)`$. The errors from grid endpoints are bounded in the same way. This proves that the total for each $`s\geq1`$ equals

```math
\left(\prod_i|J_i|\right)\sum_{\boldsymbol q}\frac1R\sum_{m,S} T_{m,S}+o(X).
```

The ordinary prime number theorem, applied at the endpoints for each $`m,S`$ and summed using $`U_m\ll X/m`$, replaces $`\sum_{m,S}T_{m,S}`$ by the actual unmarked count for that $`s`$ with error $`o(X)`$.

## Restoring the smoothness condition

For $`s=0`$, the count with just the $`q_i`$ marks has the same formula, by [joint carry phases](joint-phases.md), since $`\beta\lt1`$ and $`2b_i\lt1`$. Apply inclusion-exclusion on the prime divisors of $`n+j_0`$ above $`X^\alpha`$. This uses only boundedly many $`s`$ and leaves the unmarked count of smooth integers at the anchor. The single-variable Dickman asymptotic gives that count as $`(\rho(1/\alpha)+o(1))X`$ on the shifted interval. Finally the ordered reciprocal prime sum tends to $`\prod_i\log(b_i/a_i)`$ by Mertens' theorem.

The proof uses only the first possible extra carry at the other shifts. It gives neither a joint smoothness law for several anchors nor a distribution for all their higher carry phases. The full conjecture still requires information in which several shifted factorizations are restricted at once.
