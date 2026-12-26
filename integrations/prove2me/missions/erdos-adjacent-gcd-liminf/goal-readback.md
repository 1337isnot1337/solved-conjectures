# Reading of `Prove2MeErdosAdjacentGcd.exact_liminf`

Let $`P=\{1,2,3,\ldots\}`$ with its usual order. There exists a bijection $`a:P\to P`$ such that
```math
  \liminf_{i\to\infty}
  \frac{\gcd(a(i),a(i+1))}{i}=\frac{125}{248}.
```
The same permutation is used at every index. Every positive integer occurs exactly once in the infinite list $`a(1),a(2),\ldots`$.

## Domains and conventions

For each $`i\in P`$, take the ordinary natural-number gcd of the two values at positions $`i`$ and $`i+1`$. Embed that gcd and the natural number underlying $`i`$ separately into the extended nonnegative reals $`[0,+\infty]`$, then divide to obtain $`r_i`$. The first term is $`\gcd(a(1),a(2))/1`$. There is no index zero or last index. Both inputs to the gcd are positive, and each denominator is positive and finite. Thus each $`r_i`$ is a positive finite real viewed in $`[0,+\infty]`$. The constant $`c=125/248`$ uses the same exact division, with no integer rounding.

## Quantifiers

The lower limit along `Filter.atTop` on $`P`$ is the extended nonnegative real
```math
  \sup_{N\in P}\ \inf_{\substack{i\in P\\i\ge N}} r_i.
```
Its equality to $`c`$ means that for the one bijection above, both conditions hold for every real $`\varepsilon>0`$, with the following comparisons made in the ordinary reals.

* There exists $`N\in P`$ such that every $`i\in P`$ with $`i\ge N`$ satisfies $`r_i>c-\varepsilon`$.
* For every $`M\in P`$ there exists $`i\in P`$ with $`i\ge M`$ and $`r_i<c+\varepsilon`$.

The first condition is automatic when $`\varepsilon\ge c`$ since all terms are positive. The equality concerns the lower limit only. It requires neither attainment of $`c`$ by a term nor convergence of the whole sequence.
