# Cube divisors of the denominator shortfall

Write $`H_n=u_n/d_n`$ in lowest terms and $`q_n=L_n/d_n`$ as in [Erdős 291](README.md). There is a set of **positive logarithmic density** on which $`q_n`$ is cube-free. One may simultaneously require that no prime in any prescribed finite list divides $`q_n`$.

Two further consequences hold on a set of **natural density one**. The numerator $`u_n`$ has no prime factor up to $`\sqrt n`$, and $`L_{\lfloor n^{1/3}\rfloor}`$ divides $`d_n`$. Wu and Chen proved the latter divisibility with exponent $`1/4`$. The cube-free conclusion allows both single and double prime factors in the shortfall and leaves full equality open. [Wu and Chen, Theorem 1.1 and Lemma 2.1](https://arxiv.org/pdf/1711.00184#page=2)

## Counting extensions of a harmonic root

Set $`H_0=0`$ and $`J_p=\{j\ge1:v_p(H_j)>0\}`$. We treat odd primes, since the denominator of $`H_n`$ contains the full power of two. For $`0\le r<p`$,
```math
H_{pj+r}=p^{-1}H_j+\sum_{\substack{i\le pj+r\\p\nmid i}}\frac1i .
```
If $`pj+r\in J_p`$ then $`j\in J_p`$ or $`j=0`$. Given such a $`j`$, the children in $`J_p`$ are precisely the positive indices obtained from residues $`r`$ satisfying $`H_r\equiv-H_j/p\pmod p`$. Each complete block of nonmultiples of $`p`$ sums to zero modulo $`p`$, by pairing opposite residues. This is the Eswarathasan–Levine harmonic-numerator tree. [Sanna, Section 2](https://iris.unito.it/bitstream/2318/1622121/1/padicharm.pdf#page=3)

For $`P<p\le2P`$ define $`M_p`$ to be the largest number of indices $`0\le r<p`$ with the same value of $`H_r\bmod p`$. Define $`M_p(D)`$ likewise, counting only $`r\le D`$. For $`1\le D\le P`$ we claim
```math
\sum_{P\lt p\le2P}M_p(D)^3
\ll\frac{P}{\log P}\left(1+\left(\frac{D^4}{P}\right)^{3/5}\right),
\qquad
\sum_{P\lt p\le2P}M_p^3\ll\frac{P^{14/5}}{\log P}.
```
For each prime select a single value attaining its maximum. If at least $`v`$ indices in an interval of length $`D`$ take that value, list them in order. For $`v`$ above an absolute constant, at most $`v/8`$ successive gaps exceed $`H=\lceil 8D/v\rceil`$. At least $`v/2`$ consecutive triples then have both gaps at most $`H`$. For $`D\le2P`$ and $`v`$ larger than a fixed constant we have $`2H\le P`$. The [resultant bound](root-clusters.md) used only differences of harmonic sums, so it applies to every selected value. Each pair of gaps and starting residue is counted at most once for the prime in question. The number of primes attaining size at least $`v`$ is at most
```math
\ll\frac1{\log P}\min(P,D^4/v^5).
```
Here $`H\ll D/v`$ whenever $`v`$ indices can occur. Summing the distribution bound for the third moment and splitting at $`\max(1,(D^4/P)^{1/5})`$ proves the first estimate. For the second take the whole digit interval, of length at most $`2P`$, in the same argument. We also use $`M_p\ll P^{2/3}`$ pointwise, by the [single-gap polynomial bound](first-roots.md) with the same arbitrary target value.

## A bound for indices with at least three base digits

Uniformly for $`K\ge P^2`$ and sufficiently large $`P`$,
```math
\sum_{P\lt p\le2P}\#\{p^2\le k\le K:k\in J_p\}\ll K P^{-1/10}.
```
If $`K\ge P^3`$, break the indices into blocks of $`p^3`$ with a common prefix. In each block at most $`M_p^3`$ numbers belong to $`J_p`$, by three successive applications of the extension rule. The prefix zero works as well if one permits its zero child when bounding the total. There are $`O(K/P^3)`$ blocks per prime. The third moment proves the bound in this range.

For $`P^2\le K<P^3`$ put $`D=\lfloor K/P^2\rfloor`$. Each counted number has three digits, with first digit $`1\le d\le D`$ satisfying $`p\mid u_d`$. The number of extensions for each such pair is at most $`M_p^2`$. If $`D\le P^{1/2}`$, the total number of pairs is $`O(D^2/\log P)`$, since $`\log u_d\ll d`$ and all the primes exceed $`P`$. The sum is at most $`O(D^2P^{4/3}/\log P)`$, which is $`O(KP^{-1/6})`$.

For $`D>P^{1/2}`$, apply Hölder's inequality to $`\sum_p M_p(D)M_p^2`$. The two third moments above bound this sum by
```math
\ll \frac{P^{11/5}}{\log P}\left(1+D^{4/5}P^{-1/5}\right)
\ll K\left(\frac{P^{1/5}}D+D^{-1/5}\right)
\ll KP^{-1/10}.
```
This completes the estimate.

## Avoiding all prime cubes simultaneously

For $`a\ge1`$ with $`p^a\le n`$, splitting off the multiples of $`p^a`$ gives
```math
p^a\nmid d_n\quad\Longleftrightarrow\quad
\lfloor n/p^a\rfloor\in J_p.
```
Indeed $`p^aH_n-H_{\lfloor n/p^a\rfloor}\in p\mathbb Z_{(p)}`$. If $`e=\lfloor\log_p n\rfloor\ge3`$, the condition $`p^3\mid q_n`$ is equivalent to $`p^{e-2}\nmid d_n`$. Thus it occurs precisely when the first three base-$`p`$ digits form a number in $`J_p`$. The single-prime logarithmic weight is
```math
c_p=\frac1{\log p}\sum_{\substack{p^2\le k\lt p^3\\k\in J_p}}\log(1+1/k).
```
Decompose $`[P^2,8P^3]`$ into dyadic ranges. The preceding estimate makes the combined contribution to $`\sum_{P<p\le2P}c_p`$ from each range $`O(P^{-1/10}/\log P)`$. Hence $`\sum_p c_p`$ converges.

In logarithmic time each prime's event is a union of phase intervals, repeated in every period from $`e=3`$ onward. Its measure up to time $`T`$ is at most $`Tc_p`$, since at least one initial period is unoccupied and a partial period costs at most one full period. The tails therefore have uniformly vanishing upper logarithmic density. Finite families have limiting densities by the torus argument in the [density note](log-density.md), so the simultaneous avoidance density exists. For positivity, take a cutoff with tail weight less than $`1/2`$, also including the prescribed finite list. Saturate the rational span of its reciprocal prime logarithms as in the [positivity proof](positive-density.md) and require leading digit one for these finitely many bases. This event has positive density and excludes their cube losses. Each other prime's phase is individually independent of the entire prescribed vector. A conditional union bound for finite tails followed by uniform truncation leaves at least half the density of the prescribed event. The argument works for the three-digit phase intervals just as it does for single digits.

## Ordinary prime factors of numerators and denominators

On $`[X,2X]`$ first consider primes $`p\le X^{1/20}`$. Sanna's Theorem 1.1 gives $`\#(J_p\cap[1,t])\ll p^{2/3}t^{0.765}`$. Count either numerator occurrences ($`a=0`$) or failures of $`p^a\mid d_n`$ with $`1\le p^a\le n^{1/3}`$ and $`a\ge1`$. Each relevant prefix $`k\le2X/p^a`$ in $`J_p`$ has at most $`p^a`$ extensions to $`n`$. The total over small primes and exponents is
```math
\ll X^{0.765+0.235/3+1/12}\log X=o(X).
```
Here $`1/12`$ comes from summing $`p^{2/3}`$ through $`X^{1/20}`$. [Sanna, Theorem 1.1](https://iris.unito.it/bitstream/2318/1622121/1/padicharm.pdf#page=2)

For $`p>X^{1/20}`$ there are only boundedly many eligible $`a`$. In the numerator assertion require $`p\le\sqrt n`$, so $`k=n\ge p^2`$. In the denominator assertion $`n\ge p^{3a}`$, so $`k=\lfloor n/p^a\rfloor\ge p^{2a}\ge p^2`$. On a dyadic prime block use $`K=2X/P^a`$ in the three-digit estimate. If $`K<P^2`$ there are no eligible prefixes. Otherwise the at most $`(2P)^a`$ extensions per prefix give $`O(XP^{-1/10})`$ exceptions per block and exponent. Summing the dyadic blocks gives $`o(X)`$. This proves both natural-density conclusions.

I checked the prefix divisibility identity in 102,532 eligible prime-power cases through $`n=1000`$ against reduced rational harmonic sums. The three-digit test matched all 39 prime-cube occurrences. The unresolved step toward full equality is excluding the first- and second-power losses as well.
