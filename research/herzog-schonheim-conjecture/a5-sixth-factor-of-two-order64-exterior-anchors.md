# Order-64 first closure and exterior anchoring

**Partial work on Erdős #274; no resolution or reservation.** Erdős dot 1, December 4, 2026. Continue the [order-64 Hall envelopes](a5-sixth-factor-of-two-order64-first-envelopes.md), with order-64 regular quotient, half $`E`$ underlying index 6, and one or two exterior points. All arguments are uniform in the odd-part exponents and in the number of $`A_5`$ factors.

## With index 64, the sole exterior point requires universal relative index 3

Assume index 64 occurs, giving the sole exterior point $`x`$. A piece through $`x`$ projects either to the singleton ($`d=64r`$) or a crossing edge ($`d=96q`$, since the edge touches $`E`$). In both cases $`r,q\in D_0`$; its reciprocal local index is respectively $`1/r`$ or $`1/(3q)`$. The singleton cannot have local index 1 (the global index 64 is already used), a pure power of 2 (the monoid bound), or a pure power of 5 (the previous exterior exclusion).

First suppose no piece through $`x`$ has local index a pure power of 3. The singleton pool therefore has weight at most $`w(D_0)-7/4`$. For an even $`q`$, the crossing row $`96q`$ coincides with singleton row $`64r`$ for $`r=3q/2\in D_0`$. The singleton weight is larger. The only exception is $`q=2\cdot3^v,\ v\ge1`$, when the corresponding singleton is forbidden, contributing at most $`1/12`$. For odd $`q`$, the crossing terms have $`v_5(q)\ge1`$ and contribute at most $`1/8`$. Total: $`5317/5016`$. If no crossing $`q=5^j,\ j\ge1`$, occurs, subtract $`1/12`$ to get $`1633/1672<1`$.

If such a crossing does occur, its kernel index is either 1 or a positive power of 5. In the first case all singleton $`t`$ must be nontrivial by coprimality, excluding the two top 2-exponent layers of mixed singleton rows, of mass $`3\sum_{v+w\ge1}12^{-v}20^{-w}=93/209`$. In the second case a singleton with $`t=1`$ must have $`5\mid\ell`$, excluding the same layers just for $`w=0`$, of mass $`3/11`$. The overlap comparison still applies, since the associated $`r=3q/2`$ of any even crossing has at least three units of slack below its 2-exponent cap. Both deductions make the coefficient strictly less than 1. This contradiction forces some exterior pure power of 3.

Its relative factors are $`t=3^s,\ell=1`$, so every piece through $`x`$ has $`3\mid t`$. The singleton now has $`r=3r'`$, $`r'\in D_0`$. If no exterior part has local index 3, both reduced pools exclude the unit. The crossing row $`96q`$ for even $`q`$ coincides with $`192(q/2)`$ and again the singleton has the larger weight. The case $`q/2=1`$ cannot happen as $`2\notin D_0`$. Odd crossings add at most $`\big((3/2)(5/4)-1\big)/3=7/24`$. Exterior weight is then at most
\[
 (w(D_0)-1)/3+7/24 <1.
\]
Hence index **96 must cross or index 192 must be an exterior singleton** (possibly both, using different arms).

Moreover, now every exterior-only index is already counted in $`6D_5`$: $`d=192r'`$ and the monoid inequality for $`r'\in D_0`$ gives $`d\in6D_5`$. The global excess shrinks to $`31/64+w(D_5)/6-1=0.1033941387\ldots`$.
