# A local obstruction to polynomial prime constructions

Fix a nonzero integer $`k`$ having an odd prime divisor. Suppose $`n`$ divides $`2^n-k`$, and $`p`$ is an odd prime divisor of $`n`$. Then $`p`$ does not divide $`k`$. For every pair of integers $`b\ge1`$ and $`a`$ such that $`bn\equiv a\pmod{p-1}`$, define
```math
H_k(a,b)=2^{\max(a,0)}-2^{\max(-a,0)}k^b.
```
Then $`H_k(a,b)`$ is nonzero and divisible by $`p`$. Indeed the defining congruence gives $`2^{bn}\equiv k^b\pmod p`$, and Fermat reduces the exponent to $`a`$, allowing negative powers since $`2`$ is invertible. Clear the denominator. An odd prime dividing $`k`$ divides just one term of $`H_k`$. In particular
```math
\log p\le \log 2+|a|\log 2+b\log |k|.
```
Thus at each prime of a solution the residue of its exponent cannot have a rational representation of arbitrarily small numerator and denominator relative to the logarithm of that prime.

**Polynomial families.** Let $`F`$ be a fixed rational polynomial, $`A,B`$ fixed integers with $`A\ne0`$, and let $`t`$ range over integers with $`n=F(t)`$ a positive integer and $`p=At+B`$ an odd prime factor of $`n`$. Only finitely many such $`t`$ can give $`n\in A(k)`$. In fact their prime factors $`p`$ of the displayed form are contained in an explicit finite list.

To construct the list, write $`F((X-B)/A)=P(X)/D`$ with $`P`$ in $`\mathbb Z[X]`$ and positive integer $`D`$. Then $`Dn=P(p)\equiv P(1)\pmod{p-1}`$, so $`p`$ divides the fixed nonzero integer $`H_k(P(1),D)`$. Each prime divisor determines at most one $`t`$. This proof also works on any integer subsequence where $`F(t)`$ is integral. The argument needs only one varying affine prime factor, regardless of how the complementary cofactor factors.

For instance, a Carmichael-style construction with $`n=(6t+1)(12t+1)(18t+1)`$ would have $`p=6t+1`$, $`D=1`$ and $`P(X)=X(2X-1)(3X-2)`$. Hence $`p`$ divides $`2-k`$. Requiring all three factors to be prime cannot evade the obstruction. Taking $`k=2`$ makes this particular integer zero, precisely where the argument loses force. More generally the proof covers a polynomial prime factor $`p=G(t)`$ whenever some fixed $`D\ge1`$ and $`a`$ satisfy $`DF(t)-a=(G(t)-1)Q(t)`$ for integer-valued $`Q(t)`$.

**Remaining route.** The obstruction applies to fixed formulas. It gives no upper bound on the primes in a general solution, since the exponent modulo $`p-1`$ can vary with unbounded arithmetic complexity. For a construction by products one must allow the complementary cofactors to vary in a way that escapes all fixed linear relations in the local exponent.

## Two varying primes cannot be too close to a fixed ratio

Fix positive integers $`m,a,b`$ and an integer $`k`$ having an odd prime factor. Suppose $`n=mpq\in A(k)`$ for distinct odd primes $`p,q`$. Along any such sequence where both primes tend to infinity,
```math
\liminf\frac{|bq-ap|}{\log(pq)}\ \ge\ \frac1{m\log 2}.
```
In particular, at fixed cofactor $`m`$ and slope one the gap between two comparable prime factors is at least $`(2-o(1))\log p/(m\log2)`$. This excludes bounded-gap prime clusters and gives a quantitative obstruction at the scale of the average prime gap. The use of both local congruences gains a factor of two at slope one over estimating either prime separately.

Swap the roles of $`p,q`$ and $`a,b`$ if necessary so $`h=bq-ap>0`$. Equality of the two multiples allows only finitely many distinct prime pairs. Set $`B=2^m`$. At $`p`$ and $`q`$ respectively, Fermat gives $`B^q\equiv k`$ and $`B^p\equiv k`$. Raising these congruences to $`b`$ and $`a`$ and then reducing the exponents shows that
```math
U=\frac{B^{h+a}-k^b}{p},\qquad V=\frac{k^aB^h-B^b}{q}
```
are integers. Neither numerator vanishes because $`k`$ has an odd prime factor. Put $`C=B^{a+b}-k^{a+b}\ne0`$. Cancellation of the terms in $`B^h`$ yields the exact identity
```math
p\bigl(bk^a U-aB^a V\bigr)=bC+B^a hV.
```
If the integer in parentheses is zero, $`h\le b|C|/B^a`$ since $`V\ne0`$. Each such $`h`$ allows only finitely many $`p`$ by the first displayed divisibility. Otherwise, for $`p\ge2b|C|`$, taking absolute values and multiplying by $`q`$ gives
```math
pq\le 2B^a h\bigl(|k|^a B^h+B^b\bigr).
```
Thus $`\log(pq)\le h\log B+\log h+O_{m,a,b,k}(1)`$. On any subsequence on which $`h/\log(pq)`$ remains bounded, $`\log h=o(\log(pq))`$. This proves the claimed lower limit.

The bound concerns a fixed complementary factor. It does not control pairs far from the rational slope or the growth of that complementary factor. In particular it does not imply finiteness of semiprime solutions at a fixed residue.
