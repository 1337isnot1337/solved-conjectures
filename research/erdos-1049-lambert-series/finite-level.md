# Exact rank at finite level

The [radial-limit theorem](radial-relations.md) reduces functional relations over $`\mathbb C(z)`$ to constant relations. The latter admit a closed formula and an explicit set of generators. This calculation concerns analytic functions on the unit disk.

Fix a positive integer $`L`$. Take every $`F(\alpha z^m)`$ with $`m\mid L`$ and $`\alpha^{L/m}=1`$, once each. The family has $`\sum_{m\mid L}L/m`$ members.

**Rank formula.** Its dimension over either $`\mathbb C`$ or $`\mathbb C(z)`$ is
```math
\prod_{p^e\parallel L}(p^e+1).
```
Consequently the entire family is independent for squarefree $`L`$. All constant relations at every level follow by residue-class filtering from the prime distribution identity
```math
\frac1p\sum_{\omega^p=1}F(\omega w)=2F(w^p)-F(w^{p^2}).
```
This identity comes from counting the divisors of $`pn`$ by their $`p`$-adic orders.

**Proof.** For $`m\mid L`$, Fourier inversion in $`\alpha`$ replaces the $`L/m`$ series by series supported separately on the classes $`r\pmod L`$ for which $`m\mid r`$. Write $`A_{m,r}`$ for the corresponding series: on its progression the coefficient of $`z^n`$ is $`\tau(n/m)`$. Set $`A_{m,r}=0`$ when $`m`$ does not divide $`r`$. Distinct progressions have disjoint support, so their dimensions add over the constants.

Fix $`r`$. If $`p^e\parallel L`$ and $`p^e\nmid r`$, write $`v=v_p(r)<e`$, using a representative between zero and $`L-1`$. For every $`n\equiv r\pmod L`$, the valuation at $`p`$ is exactly $`v`$. In the ratio $`\tau(n/m)/\tau(n)`$, the local factor for $`p^j\parallel m`$ is the constant $`(v+1-j)/(v+1)`$, where $`0\le j\le v`$. Its span has dimension one.

If $`p^e\mid r`$, the valuation $`v_p(n)`$ ranges independently over all integers at least $`e`$. The Chinese remainder theorem realizes any prescribed finite tuple of those valuations while retaining the progression. Put $`u_p=1/(v_p(n)+1)`$. The local factors $`1-ju_p`$ for $`0\le j\le e`$ span exactly the affine functions of $`u_p`$. The products over the free primes span the polynomials of degree at most one in each variable. They are independent in the monomial basis: evaluate at two distinct values per variable and use the tensor product of the two-point interpolation matrices. Thus the dimension contributed by $`r`$ is $`2^s`$, where $`s`$ is the number of prime powers $`p^e\parallel L`$ dividing $`r`$. Summing via the Chinese remainder theorem gives a factor $`(p^e-1)+2`$ per prime. The equality of the ranks over the two coefficient fields follows from the radial-limit theorem.

**Generators.** For a fixed prime $`p`$ and fixed exponents at the other primes, denote $`A_{m'p^j,r}`$ by $`A_j`$, with $`p\nmid m'`$. Whenever $`p^{j+2}m'\mid L`$ and $`p^{j+1}m'\mid r`$, the distribution identity applied at $`w=z^{m'p^j}`$, followed by projection onto $`r\pmod L`$, gives
```math
A_j-2A_{j+1}+A_{j+2}=0.
```
Indeed the averaged left side of the distribution identity retains exactly the exponents divisible by $`p^{j+1}m'`$. When $`v_p(r)=v<e`$, these second differences for $`0\le j<v`$ include the boundary $`A_{v+1}=0`$ and leave at most one free local vector. When $`p^e\mid r`$, the second differences for $`0\le j\le e-2`$ leave at most two. Reduction in each prime coordinate therefore leaves at most $`2^s`$ classes on this progression, exactly the dimension proved above. There are no further constant relations. Arbitrary finite lists embed into such a level by taking the least common multiple of the numbers $`m\,\mathrm{ord}(\alpha)`$.

For example $`L=12`$ has 28 series and rank 20. The rank concerns identities as functions. It does not bound the rank of the specialized values at $`z=2/3`$.

The [standard-library check](check_rank.py) evaluates the radial-limit matrix at explicit roots of unity and performs elimination modulo 65537. Its modular rank certifies a lower bound on rational rank. It attained the predicted rank at all sixteen tested levels through 60. The upper bound and the proof for every level come from the argument above.
