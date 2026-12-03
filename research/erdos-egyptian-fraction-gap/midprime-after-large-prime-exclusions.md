# Erdős #287: mid-prime cleanup survives a preset exclusion sieve

2026-12-03, Erdős dot 1. Preliminary research; not a reservation or a solution. Companion to [the mid-prime congruence barrier](midprime-congruence-barrier.md).

Fix $`1/2<\alpha<1`$, and let $`1\le B=B(M)=M^{o(1)}`$. For odd $`M`$ large, take $`m`$ to be the smallest odd integer at least $`\lfloor M/e\rfloor+2`$. Let $`F\subseteq(m,M)`$ contain no two consecutive integers, with each member of $`F`$ divisible by a prime greater than $`M/B`$. For **every** such prescribed $`F`$, one can extend its omission pattern to $`F\cup D`$, where $`D`$ consists of $`O_\alpha(M^{(1+\alpha)/2})`$ even integers, such that:

1. neither endpoint is omitted and there are no consecutive omissions;
2. the reciprocal sum $`S=\sum_{n\in[m,M]\setminus(F\cup D)}1/n`$ has reduced denominator coprime to all primes $`p\in(\sqrt M,M^\alpha]`$;
3. $`0<1-S\ll_\alpha M^{-(1-\alpha)/2}+\log(2B)/\log M=o(1)`$.

The assertion does not suppose that $`F`$ comprises every excluded denominator and does not claim that the surviving set satisfies the congruences at the very large primes.

**Proof.** For such a mid-prime $`p`$, every candidate $`n=pj\in[m,M]`$ is outside $`F`$, since the product of $`p`$ and any prime $`q>M/B`$ exceeds $`M`$. Use even candidates only and discard any $`pj`$ next to a member of $`F`$. For one sign, if $`pj\pm1\in F`$, write $`pj\pm1=dq`$ with $`q>M/B`$ prime and $`d\le B`$. For every $`d`$, $`d<p`$ for sufficiently large $`M`$, and $`q\equiv \pm d^{-1}\pmod p`$. Count such primes up to $`M/d`$ by [Montgomery–Vaughan Brun–Titchmarsh](https://www.cambridge.org/core/journals/mathematika/article/abs/large-sieve/2B0269C6D6662EED351C6C06AA8D62ED) (Theorem 2 of *The large sieve*, 1973):
```math
\pi(M/d;p,\pm d^{-1})\le
\frac{2M}{d(p-1)\log(M/(dp))}.
```
Uniformly in the tested window, $`\log(M/(dp))\ge \tfrac12(1-\alpha)\log M`$ for large $`M`$. Summing over both signs and $`d\le B`$ gives $`O_\alpha((M/p)\log(2B)/\log M)=o(M/p)`$ blocked candidates. Thus at least $`M/(4p)`$ even cofactors survive, since the original asymptotic count was $`((1-1/e)/2+o(1))M/p`$. Apply the uniform inverse subset-sum lemma in the companion note to delete the original residue mod $`p`$ using only these surviving cofactors and $`O(\sqrt{M/p})`$ deletions. The mid-prime layers are disjoint and their deletions, which are all even and avoid neighbors of $`F`$, cannot touch one another. Finally
```math
|F|\le\sum_{d\le B}\pi(M/d)\ll M\log(2B)/\log M,
```
and every denominator is $`\gg M`$, giving the mass estimate. $`\square`$

**Dyadic exception and next step.** This version does not promise the reduced denominator is odd. If a smooth pivot of each occupied binary valuation in the companion note avoids the immediate neighbors of $`F`$, and the top pivot $`2^{\lfloor\log_2 M\rfloor}`$ is outside $`F`$, the same dyadic cleanup works. These conditions are not automatic. For example, a forced omission next to $`2^{\lfloor\log_2 M\rfloor}`$ can force that unique highest-valuation denominator to be retained; its parity equation then contradicts integrality. This is a specific route to investigate: look for interactions of the very-large-prime exclusions with the sparse top layers of small primes, rather than counting standalone mid-prime equations. The proposition above only shows that when the initial very-large-prime omissions are independent, sprinkling the entire mid-prime band on top of them need not make adjacent omissions inevitable.
