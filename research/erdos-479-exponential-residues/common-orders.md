# A quadratic threshold for a common order

Fix a nonzero integer $`k`$ with an odd prime divisor. For every constant $`C>0`$,
```math
\max_{1\le L\le Cn^2}\log\gcd(|2^n-k|,2^L-1)=o_{k,C}(n)
\qquad(n\to\infty).
```
Consequently, for any fixed $`\delta>0`$, uniformly over odd divisors $`d`$ of $`2^n-k`$ with $`d\ge\exp(\delta n)`$,
```math
\frac{\mathrm{ord}_d(2)}{n^2}\longrightarrow\infty,
\qquad
\frac{\mathrm{ord}_d(k)}{n}\longrightarrow\infty .
```
The uniformity includes the whole odd part of the exponential difference for any $`\delta\lt\log 2`$ and sufficiently large $`n`$.

**Proof.** Write $`L=bn+a`$ by Euclidean division, with $`0\le a\lt n`$ and $`0\le b\le Cn`$. In the group of rational $`S`$-units for the places over infinity and $`2k`$, take
```math
u=2^n/k,\qquad v=2^a k^b .
```
Their logarithmic heights are $`O_{k,C}(n)`$. These units are multiplicatively independent. Indeed if $`u^i v^j=1`$, independence of $`2`$ and $`|k|`$ gives $`ni+aj=0`$ and $`-i+bj=0`$, hence $`Lj=0`$. This uses $`L\ge1`$ and also handles negative $`k`$.

Let $`g=\gcd(|2^n-k|,2^L-1)`$. Every prime of $`g`$ is coprime to $`2k`$. Modulo $`g`$ one has $`u\equiv1`$ and $`v\equiv2^{a+nb}=2^L\equiv1`$. This holds modulo the full prime powers, including multiplicities. Thus in the sum of negative local logarithms of $`\max(|u-1|_w,|v-1|_w)`$, the places dividing $`g`$ contribute at most $`-\log g`$. All other terms are nonpositive.

[Corvaja and Zannier, Proposition 2, display (2.8)](https://arxiv.org/pdf/math/0311030) says that, apart from finitely many exceptional pairs, a negative sum below minus $`\epsilon\max(h(u),h(v))`$ forces multiplicative dependence. If $`\log g\ge\eta n`$ on an infinite sequence for some $`\eta>0`$, take $`\epsilon`$ smaller than $`\eta`$ divided by a uniform constant in the height bound. The first coordinates grow in height with $`n`$, excluding the finite exceptional set. This contradicts independence and proves the uniform maximum estimate.

If $`L=\mathrm{ord}_d(2)\le Cn^2`$, the gcd in the estimate is at least $`d`$. This contradicts $`\log d\ge\delta n`$ for large $`n`$, for each fixed $`C`$. Since $`k\equiv2^n\pmod d`$, its order is $`L/\gcd(L,n)\ge L/n`$. For the assertion about the whole odd part, the power of two dividing $`2^n-k`$ is constant once $`n`$ exceeds the exponent of two in $`k`$.

**Consequence for the attempted construction.** A family of factors of $`2^n-k`$ whose orders of two all divide one common $`O(n^2)`$ exponent accounts for subexponential total divisor size, including multiplicities up to those in the common gcd. For the known targets $`k=\pm2^r`$, the whole odd part instead has order dividing $`2(n-r)`$ once $`n>r`$. This explains precisely which feature of the negative-power primitive-divisor proof fails. A successful extension can use a single small factor or factors with unrelated large orders. This estimate neither requires $`n\in A(k)`$ nor proves or refutes Graham’s assertion.
