# Long initial gaps for actual integer residues

There are absolute positive constants $`c,C`$ with the following property. For all sufficiently large $`K`$, at least
```math
K\exp\bigl(-C(\log K)^{2/3}\bigr)
```
odd integers $`k\in[K,2K]`$ have **no** solution $`2\le n\le\exp(c(\log K)^{1/3})`$ to $`n\mid 2^n-k`$. The same holds in $`[-2K,-K]`$. This excludes congruences even when $`n<|k|`$ and the least nonnegative residue differs from $`k`$. Each of these inputs nevertheless has a nontrivial solution: every prime dividing $`|k-2|`$ is one. Thus the first nontrivial solution can exceed every fixed power of $`\log |k|`$. The input varies here.

**Removing small least prime factors.** Write $`T=\log K`$, $`y=T^{2/3}`$, $`P=\prod_{p\le y}p`$, $`X=\lfloor\exp(cT^{1/3})\rfloor`$. Sample $`k`$ uniformly from the $`J`$ integers in the interval congruent to one modulo $`P`$. Chebyshev’s estimate for the primorial gives $`J\gg K\exp(-O(y))`$. If the least prime factor $`p`$ of $`n>1`$ is at most $`y`$, then $`2^n\equiv k\equiv1\pmod p`$ is impossible. This is immediate for two. For odd $`p`$, the order of two would divide both $`n`$ and $`p-1`$, which are coprime, though the order exceeds one.

Only the $`y`$-rough integers $`n`$ in $`[2,X]`$ remain, meaning their prime factors exceed $`y`$. Put $`L=\log X/\log y`$. By Mertens’ product theorem,
```math
\sum_{\substack{n\le X\\(n,P)=1}}\frac1n
\le\prod_{y\lt p\le X}(1-1/p)^{-1}\ll L.
```
Every such $`n`$ has at most $`L`$ prime factors with multiplicity. In particular the sum of $`1/d`$ over rough $`d\le X`$ sharing any prime with $`n`$ is at most $`O(L)\sum_{p\mid n}1/p=O(L^2/y)=o(1)`$.

**An independent model for the residue restrictions.** For each prime $`y<p\le X`$, put $`q_p=p^{e_p}`$ where $`e_p`$ is the largest exponent with $`q_p\le X`$. First give each $`p`$ an independent uniform point in $`[0,1)`$, read to $`B=\lceil3\log_2 X\rceil`$ binary digits. The first $`e_p`$ digits in base $`p`$ of the underlying point encode a residue modulo $`q_p`$ in reverse order: its first base-$`p`$ digit is the least significant residue digit. Consequently a restriction modulo $`p^a`$, for $`a\le e_p`$, specifies a single interval of length $`p^{-a}`$.

For each rough $`n`$, enlarge each constituent prime-power interval for $`k\equiv2^n\pmod n`$ to the union of binary cells at depth $`B`$ that meet it. Call their joint event $`E_n`$. The length at $`p^a\parallel n`$ is at most $`p^{-a}+2^{1-B}`$. The independent-model probability of $`E_n`$ is at most $`(1+o(1))/n`$ uniformly: every $`p^a\le X`$, $`2^{-B}\le X^{-3}`$, and there are at most $`L`$ factors. Events for coprime moduli use disjoint sets of bits. In the asymmetric Lovász local lemma take weights $`2/n`$ and neighbors sharing a prime. The product of one minus the neighbor weights is at least one minus their sum, which tends uniformly to one by the preceding bound. The hypotheses hold, giving
```math
\Pr(\text{no }E_n)\ \ge\ \prod_n(1-2/n)\ \ge\ \exp(-O(L)).
```

**Writing the event as a Boolean formula.** A consecutive run of cells at binary depth $`B`$ is the disjoint union of at most $`2B+1`$ binary prefix intervals, by the binary interval decomposition. Each prefix is a conjunction of bit literals. Thus $`E_n`$ is the union of at most $`(2B+1)^{\omega(n)}`$ conjunctions. The event that *some* $`E_n`$ occurs is one disjunctive normal form (DNF) with at most $`X(2B+1)^L\le X^3`$ terms for large $`K`$, since $`\log(2B+1)\le2\log y`$.

**Transfer to ordinary integers.** For the actual sampled $`k`$, reverse the base-$`p`$ digits of $`k\bmod q_p`$ as above and choose a uniform point of its corresponding interval of length $`1/q_p`$, independently at the different primes conditional on $`k`$. Read its first $`B`$ binary digits. An actual solution necessarily triggers $`E_n`$ in this enlarged model. Thus avoiding the DNF certifies an actual gap for the sampled integer.

The number of bits is $`D\le BX`$. Any set of $`r`$ bit positions touches at most $`r`$ prime blocks. By CRT the joint residues on those blocks differ from uniform in total variation by at most $`X^r/J`$: consecutive indices of the arithmetic progression run through complete periods of length at most $`X^r`$, with at most one incomplete period. Randomizing within the intervals preserves that bound. Uniform joint residues give independent uniform points and hence fair independent bits.

Here are details to allow the use of an exact bounded-independence theorem. If $`\mu`$ is the resulting bit law, every nonconstant parity on at most $`r`$ positions has expectation in absolute value at most $`2X^r/J`$. Let $`A`$ be the sum of the absolute values of those expectations, so $`A\le2(D+1)^rX^r/J`$. Relative to the uniform bit law, write $`f`$ for the density of $`\mu`$ and $`g`$ for the sum of its nonconstant Fourier terms of degrees at most $`r`$. Then $`|g|\le A`$, and $`(f+A-g)/(1+A)`$ is a probability density with all those coefficients zero. Its distribution is exactly $`r`$-wise independent and within total variation $`A`$ of $`\mu`$ (it mixes $`\mu`$ with a nonnegative measure of mass $`A`$ before normalizing).

By [Bazzi’s DNF theorem](https://doi.org/10.1137/070691954), in the [bound stated by Razborov](https://people.cs.uchicago.edu/~razborov/files/bazzi.pdf), setting $`r=\lceil C_1(\log X)^2\rceil`$ for a sufficiently large absolute $`C_1`$ makes any such DNF’s probability under an $`r`$-wise independent law differ from its fair independent-bit probability by at most $`X^{-2}`$. Fix $`c>0`$ sufficiently small after $`C_1`$. Then $`\log A\le O(C_1(\log X)^3)-T+O(y)\le-T/2`$ whenever $`A>0`$. Both errors are $`o(\exp(-O(L)))`$ in the sense that they are negligible compared with $`\exp(-C_2 L)`$ for every fixed $`C_2`$.

Therefore a proportion at least $`\exp(-O(L))`$ of the actual progression avoids all the congruences in the asserted range. Multiplying by $`J`$, and using $`L=o(y)`$, gives the stated count, enlarging $`C`$ if necessary. The same progression count and CRT argument work in the negative interval. No fixed input is shown to have finitely many solutions.
