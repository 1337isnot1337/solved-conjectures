# Large prime factors supply almost all of a harmonic numerator

Write $`H_n=u_n/d_n`$ in lowest terms and let $`E_n`$ be the product of the prime powers in $`u_n`$ whose bases exceed $`n`$, with their full multiplicities. Then
```math
\sum_{n\le X}\log\frac{u_n}{E_n}\ll X^{5/3}\log(2X).
```
In particular, for each fixed $`\epsilon>0`$ the relation
```math
\log E_n=\log L_n+O(n^{2/3+\epsilon})
```
holds on a set of natural density one. Only $`O(X^{2/3}\log(2X))`$ indices $`n\le X`$ have no prime factor of $`u_n`$ greater than $`n`$.

This concerns the source of new bad digits in [Erdős 291](README.md). Almost every integer $`n`$ is a nonterminal bad digit for some prime $`p>n+1`$. Such a prime causes denominator cancellation on $`[np,(n+1)p)`$ and its dilates by powers of $`p`$. Its size relative to $`n`$ determines where the new intervals land.

## The primes that can occur below the index

Let $`S(X)`$ be the union of the prime divisors of the denominator shortfalls $`q_n`$ for $`n\le X`$. Then
```math
|S(X)|\ll X^{2/3}/\log(2X).
```
There are this many primes up to $`X^{2/3}`$ by the elementary upper bound for the prime counting function. Above this cutoff a cancellation prime has exponent one in $`L_n`$. It divides $`u_d`$ for $`d=\lfloor n/p\rfloor\le X^{1/3}`$ by [Shiu’s leading-digit criterion](https://arxiv.org/pdf/1607.02863#page=2). The product of all candidate numerators has logarithm $`O(X^{2/3})`$, since $`u_d\le L_dH_d`$ and $`\log u_d=O(d)`$. Every prime here costs at least $`(2/3)\log X`$ in that product.

Two consequences follow. First, $`\log\mathop{\mathrm{lcm}}_{n\le X}q_n\ll X^{2/3}`$, since the largest power contributed by each prime is at most $`X`$. Hence $`\log u_n=\log L_n+O(n^{2/3})`$ for all large $`n`$, using $`u_n=L_nH_n/q_n`$. Second, whenever $`p\le n`$ divides $`u_n`$, that prime belongs to $`S(X)`$: it divides $`L_n`$ and is absent from the reduced denominator.

## Controlling arbitrarily high valuations

Fix any prime $`p`$. If $`p^j`$ divides both $`u_m`$ and $`u_n`$ with $`1\le m<n\le X`$, then $`v_p(H_n-H_m)\ge j`$. Write the nonzero difference as $`A/B`$ using $`B=\prod_{i=m+1}^n i`$. The positive integer $`A`$ is at most $`(n-m)X^{n-m-1}\le X^{n-m}`$. Consequently
```math
n-m\ge\frac{j\log p}{\log X}.
```
At most $`1+X\log X/(j\log p)`$ indices through $`X`$ can have $`p^j\mid u_n`$. The height bound forces $`j\le C X/\log p`$ whenever any such index occurs. Summing over $`j`$ gives, uniformly in $`p`$,
```math
\sum_{n\le X} v_p(u_n)\log p\ll X\log^2(2X).
```
This argument needs no bound on an individual positive harmonic valuation beyond the numerator height.

Every prime contributing to $`u_n/E_n`$ belongs to $`S(X)`$. Multiplying the uniform estimate by the bound for $`|S(X)|`$ gives the asserted aggregate bound. Markov's inequality on dyadic blocks now gives $`\log(u_n/E_n)\le n^{2/3+\epsilon}`$ at natural density one. The prime number theorem gives $`\log L_n\sim n`$. On a block $`[X,2X]`$ each $`E_n=1`$ therefore costs $`\gg X`$ in the aggregate bound, proving the exceptional count after dyadic summation.

## Consequences and the remaining gap

The additional exclusion of indices for which $`n+1`$ is prime costs a set of density zero. At every remaining index with $`E_n>1`$, each prime dividing $`E_n`$ generates a nonterminal root. In fact there are $`\gg \log Y/(\log\log Y)^2`$ distinct primes up to $`Y`$ with a nonterminal root for sufficiently large $`Y`$. To see this, sum $`\log E_n`$ over $`X<n\le2X`$ with $`n+1`$ composite. The total is $`\gg X^2`$. Each contributing prime is at most $`e^{C'X}`$ and supplies at most $`O(X\log^2 X)`$ by the valuation estimate. Take $`X=(\log Y)/C'`$.

Even a numerator with a single enormous prime factor can generate very little logarithmic cancellation weight. The argument controls the mass $`\sum v_p(u_n)\log p`$ of the prime factors. A proof of full denominator equality still needs control of their positions in $`[np^a,(n+1)p^a)`$.

## Mean size of the cancellation primes

Let $`\mathop{\mathrm{rad}}(q)`$ be the product of the distinct prime divisors of $`q`$. The external factors just proved to exist give an unconditional lower bound
```math
\frac1{\log X}\sum_{n\le X}\frac{\log\mathop{\mathrm{rad}}(q_n)}{n}
\ \ge\ (2-o(1))\log\log X .
```
One copy of the main term comes from the terminal digits, the other from nonterminal ones. This average allows cancellation primes of very different sizes. It gives no bound on how often $`q_n=1`$.

Put $`T=\log X`$. For any bad digit $`d`$ in base $`p`$, complete occupied periods in logarithmic time give at least $`(T-2\log p)\log(1+1/d)`$ toward the integral of $`\log\mathop{\mathrm{rad}}(q_{\lfloor e^t\rfloor})`$ on $`[0,T]`$ whenever $`2\log p\le T`$. Each time a prime occurs it contributes $`\log p`$, and distinct digits of the same base have disjoint intervals. The integral is at most the discrete weighted sum, since $`\log(1+1/n)\le1/n`$. [Logarithmic periods](log-density.md)

For terminal digits $`d=p-1`$, sum this estimate over odd primes $`p\le e^{T/2}`$. The classical prime sums $`\sum_{p\le y}1/p=\log\log y+O(1)`$ and $`\sum_{p\le y}(\log p)/p=O(\log y)`$ give $`T\log T-O(T)`$.

For each integer $`d\ge2`$ with $`E_d>1`$ and $`d+1`$ composite, choose one prime $`p>d+1`$ dividing $`u_d`$. It has $`\log p\le C d`$. Use all such $`d\le T/(2C)`$ and add their nonterminal digit contributions. The indices with $`E_d=1`$ have a convergent reciprocal sum by the exceptional-count bound above. The indices with $`d+1`$ prime cost at most $`O(\log\log(3T))`$ in reciprocal mass. The error from subtracting the initial periods is $`O(\sum_{d\le T/(2C)}d/d)=O(T)`$. This gives a further $`T\log T-O(T\log\log(3T))`$. No digit counted in the terminal contribution is used again. Combining the estimates proves the lower bound.

## What polynomial-size external factors would require

Fix $`1<a<3/2`$ and $`0<b<(6-4a)/5`$. For a set of indices of natural density one, either $`u_n`$ has a prime factor exceeding $`n^a`$, or there exists $`n<p\le n^a`$ with $`v_p(u_n)>n^b`$. In particular Boyd's conjecture that no fourth prime power divides any reduced harmonic numerator would imply that almost every $`u_n`$ has a prime factor larger than $`n^a`$ for each fixed $`a<3/2`$ with $`a>1`$. The disjunction is unconditional. [Carofiglio, Cherubini and Gambini, Conjecture 1.3](https://arxiv.org/abs/2503.15714)

For $`X<n\le2X`$ and $`n<p\le n^a`$, divide the primes into dyadic blocks $`[P,2P]`$ with $`P\asymp X`$ or $`X\ll P\ll X^a`$. A contributing $`n`$ is in $`B_p\cap[1,2X]`$. In the [triple estimate](root-clusters.md) take $`H\asymp(PX)^{1/5}`$ and $`D_p=\min(p-1,\lfloor2X\rfloor)`$. The number of prime-index incidences is $`O((P+(PX)^{4/5})/\log P)`$ per block. After weighting by $`\log p`$ and summing dyadically this is $`O(X^{4(1+a)/5})`$. Capping each exponent at $`(2X)^b`$ consequently yields total logarithmic mass $`O(X^{b+4(1+a)/5})=o(X^2)`$. But $`\log E_n\sim n`$ at natural density one. If neither alternative held, the capped contribution at each such typical index would be at least a constant times $`X`$. Only $`o(X)`$ indices in the block can meet that condition.
