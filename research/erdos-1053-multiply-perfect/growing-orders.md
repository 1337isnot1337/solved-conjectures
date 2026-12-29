# A sieve for growing prime divisors of exponent successors

**Fixed versus growing divisors.** [Yi Yu, Theorem 1](https://zenodo.org/records/24729999/files/ext_erdosproblems_1053_erdos_1053_sc_ext1.pdf#page=1) charges a prime $p$ if $`v_p(n)>Bp^D`$ or $`v_p(n)+1`$ has no prime factor at most $`B+1`$, for fixed $B,D$. The sieve below instead allows the cutoff for the least prime divisor of the successor to grow with $p$ and bounds the number of exceptions to its power condition.

Write $`a_p=v_p(n)`$ for all primes, including those absent from $`n`$, and suppose $`\sigma(n)=kn`$ with $`k`$ integral. Fix $`A\ge0`$ and an integer $`M\ge0`$. Assume that at most $`M`$ primes $`q`$ satisfy $`a_q>q^A`$. The exponents at those exceptional primes can be arbitrarily large.

**Theorem.** Uniformly for $`t`$ sufficiently large and $`2\le V\le2\log t`$, the count of primes $`t\lt p\le2t`$ dividing $`n`$ for which $`a_p+1`$ has a prime divisor at most $`V`$ is

```math
\ll_{A,M}\frac{tV}{(\log t)^2}+t^{2/3}+\log(2k).
```

**Consequences.** Fix $`\epsilon>0`$. Let $`H`$ be the reciprocal sum over prime divisors $`p\ge e^e`$ of $`n`$ whose exponent successor has least prime factor greater than $`\log p/(\log\log p)^{1+\epsilon}`$. Then

```math
k\ll_{A,M,\epsilon}e^H\log(3+H).
```

In particular the multipliers are bounded if $`H`$ is bounded. This allows exponents tending to infinity at every growing prime, for example under a uniform bound $`a_p\le C(1+\log p)^\theta`$ for fixed $`C`$ and $`0\le\theta\lt1`$. More generally, if the least factor of $`a_p+1`$ is bounded by a fixed function $`f(p)=o(\log p)`$ outside a set of divisors with reciprocal sum $`o(\log\log\log n)`$, the full little-o estimate holds on that family under the stated hypothesis on $`a_q>q^A`$.

### Average starting points for primes in progressions

We need uniform sieve constants while summing over the possible prime orders $`r`$. There exist integers $`J_r\ge1`$, one for each prime, with the following two properties and absolute constants:

```math
\sum_{r\le V}J_r\ll V,\qquad
(r-1)\sum_{2^{J_r}\lt q\le u,\ q\equiv1\pmod r}\frac1q
=\log\frac{\log u}{\log(2^{J_r})}+O(1)
\quad (u\ge2^{J_r}).
```

Here and throughout the sums indexed by $`q`$ or $`r`$ in progressions run over primes. To prove these properties, put each $`r`$ in its dyadic block $`R\le r\lt2R`$ and write $`E_r(x)=\max_{2\le s\le x}|\vartheta(s;r,1)-s/(r-1)|`$. For $`J\ge J_0=\lceil C\log(2R)\rceil`$ set

```math
D_r(J)=(r-1)\sum_{j\ge J}\frac{E_r(2^{j+1})}{2^j j}.
```

The maximal Bombieri–Vinogradov theorem gives $`\sum_{R\le r\lt2R} E_r(2^{j+1})\ll 2^j/j^4`$ for all $`j\ge J_0`$. Indeed $`2R\le (2^{j+1})^{1/3}`$ on taking $`C`$ large, which is inside the theorem's range for large $`j`$. The prime-power contribution in replacing $`\psi`$ by $`\vartheta`$ is $`O(2^{j/2}j^2)`$ per modulus, also sufficient after summation over $`r`$. Thus $`\sum_{R\le r\lt2R} D_r(J)\ll R/J^4`$. [Vaughan, The Bombieri–Vinogradov theorem](https://personal.science.psu.edu/rcv4/Bombieri.pdf)

Choose $`J_r`$ to be the first integer $`J\ge J_0`$ with $`D_r(J)\le1`$. It exists by the tail estimate. Monotonicity and summation over $`J`$ give

```math
\sum_{R\le r\lt2R} J_r
\le J_0\pi(2R)+\sum_{J\ge J_0}\sum_{R\le r\lt2R}D_r(J)\ll R.
```

Summing the dyadic blocks proves the first property. On any subinterval of $`[2^j,2^{j+1}]`$, partial summation with weight $`1/(s\log s)`$ converts the error for $`\vartheta`$ into $`O(E_r(2^{j+1})/(2^j j))`$ for the prime reciprocal sum. Summing the complete intervals and the final partial interval proves the second property. We take $`C`$ large enough that $`2^{J_r}>2r`$ for all $`r`$.

### Uniform sieve and valuation count

Take $`z=t^{1/K}`$ for a sufficiently large constant $`K=K(A)`$. At every prime up to $`z`$ remove zero. For a fixed prime $`r\le V`$, also remove the $`r-1`$ classes of multiplicative order $`r`$ for $`2^{J_r}\lt q\le z`$ with $`q\equiv1\pmod r`$, except at the at most $`M`$ primes violating the exponent cap. Write $`\rho(q)`$ for the number of removed classes. It is strictly less than $`q`$.

The product $`W=\prod_{q\le z}(1-\rho(q)/q)^{-1}`$ satisfies $`W\gg_M(\log z)^2/J_r`$. Indeed the zero classes contribute at least $`\log\log z-O(1)`$ to $`\log W`$. The second progression property adds at least $`\log(\log z/(J_r\log 2))-O(1)-M`$ when $`2^{J_r}\le z`$, since every omitted $`(r-1)/q`$ is less than one. When $`2^{J_r}>z`$ the zero classes already suffice.

For the [Selberg upper bound](reciprocal-sieve.md#uniform-upper-sieve) to have absolute constants, we also need $`\sum_{q\le z}\rho(q)\log q/q\ll\log z`$ uniformly in $`r`$. The ordinary prime sum has this bound. Above $`2^{J_r}`$, in each interval $`(z^{1/2^{i+1}},z^{1/2^i}]`$ the normalized progression reciprocal sum is $`O(1)`$ by the second property, even when the interval is truncated at the lower limit. Weighting by $`2^{-i}\log z`$ and summing gives the claim. Thus the unrestricted Selberg weights have mean logarithmic index $`O(\log z)`$. A fixed cutoff $`z^D`$ retains at least half their mass. The pairwise residue-count remainder is $`O(z^{6D})`$ uniformly, since each individual weight is at most its index and each residue count is at most its modulus. Taking $`K\ge12D`$ bounds the number surviving in $`(t,2t]`$ by $`O_M(tJ_r/(\log t)^2)+O(\sqrt t)`$.

For each donor prime in the theorem, choose one prime $`r\le V`$ dividing $`a_p+1`$. If it hits a removed nonzero class, it supplies a factor $`q`$ to $`\sigma(n)`$. Across **all** the chosen orders together, at most $`z^{A+1}+\log k/\log 2`$ distinct primes can do so. Increase $`K`$ to ensure $`z^{A+1}\le\sqrt t`$. Sum the survivor estimate over $`r\le V`$, using $`\sum J_r\ll V`$ and $`V\sqrt t\ll t^{2/3}`$. This gives the theorem.

### From the count to the multiplier

Take $`T=\max(C_{A,M,\epsilon},(1+\log(2k))^2)`$. For $`t=2^iT`$ use $`V=\max(2,2\log t/(\log\log t)^{1+\epsilon})`$, which dominates the threshold for every $`p\in(t,2t]`$ for large $`t`$. After division by $`t`$ the main terms have bounded sum, by the convergence of $`\int_T^\infty du/[u\log u(\log\log u)^{1+\epsilon}]`$. The $`t^{-1/3}`$ and $`\log(2k)/t`$ errors also have bounded sums. The contribution below $`T`$ is $`\le\log\log T+O(1)`$. Adding the $`H`$ exceptions and using the Euler product gives

```math
\log k\le H+\log\log(2+\log(2k))+O_{A,M,\epsilon}(1).
```

This first implies $`\log k\ll_{A,M,\epsilon}1+H`$. Substitution into the smaller term and exponentiation give the claimed bound.

For the last assertion, fix $`0\lt\delta\lt1`$. Beyond a constant depending on $`f,\delta`$, take $`V=2\delta\log t`$ in the count. With $`X=\log n`$, the main term of the reciprocal sum from $`T`$ to $`X`$ is $`O_{A,M}(\delta\log\log X)`$ and the errors have bounded sum. The initial contribution is $`o(\log\log X)`$, since $`k\le1+X`$; primes dividing $`n`$ above $`X`$ contribute at most $`1/\log X`$. The exceptional reciprocal sum is $`o(\log\log X)`$ by hypothesis. Letting $`\delta`$ tend to zero gives $`\log k=o(\log\log X)`$ and hence $`k=(\log\log n)^{o(1)}`$.

The same count quantifies the remaining case. If $`k\ge c_0\log\log n`$ along a sequence, the Euler product requires total reciprocal sum at least $`\log\log X-O_{c_0}(1)`$. For any fixed $`0\lt\delta\lt1`$, the primes whose exponent successor has least prime factor greater than $`\delta\log p`$ must therefore contribute at least $`(1-C_{A,M}\delta)\log\log X-o(\log\log X)`$. This follows by applying the preceding estimate to the complementary primes, without assuming any bound on the exceptional sum.

### Exponent successors with several divisors

There is a further saving when several distinct orders must work for the same base. Fix $`C>0`$ and an integer $`h>C`$. Continue to allow at most $`M`$ primes of exponent above $`q^A`$. Let $`D`$ consist of those $`p\mid n`$ for which $`a_p+1`$ has a divisor $`m\le(\log(3p))^C`$ with at least $`h`$ distinct divisors greater than one. Then

```math
\sum_{p\in D}\frac1p\le\log\log(2+\log(2k))+O_{A,M,C,h}(1).
```

For a dyadic interval starting at $`t`$, use the bound $`V=(\log(6t))^C`$ on $`m`$. Pick $`\eta>0`$ so small that $`C(1+h\eta)\lt h`$, and put $`w=\exp(V^\eta)`$. For each fixed choice of $`m`$, take any $`h`$ distinct divisors $`d>1`$. On $`w\lt q\le z=t^{1/K}`$, sieve out the $`\varphi(d)`$ classes of exact order $`d`$ whenever $`q\equiv1\pmod d`$, along with the usual zero classes. Classes of different orders are disjoint. For large $`t`$ one has $`hV+1\lt w\lt z`$. Drop the additional classes at the $`M`$ exceptional moduli.

For all $`d\le V`$ and $`w\le s\le z`$, Siegel–Walfisz and partial summation give, uniformly,

```math
\varphi(d)\sum_{w\lt q\le s,\ q\equiv1\pmod d}\frac1q
=\log\frac{\log s}{\log w}+O_{C,h,\eta}(1).
```

Indeed $`d\le(\log u)^{1/\eta}`$ throughout $`u\ge w`$. In the prime number theorem for progressions take an error $`O(u/(\log u)^J)`$ for $`\vartheta(u;d,1)`$ with $`J>2+1/\eta`$, which absorbs the factor $`\varphi(d)`$ at both endpoints and in the partial summation integral. [Vaughan, Siegel–Walfisz and primes in progressions](https://personal.science.psu.edu/rcv4/Bombieri.pdf)

The normalization is thus $`\gg (\log z)^{1+h}/(\log w)^h`$, with constants uniform in $`m,t`$. At most $`hM`$ is lost from its logarithmic lower bound. The logarithmic mean-index bound is $`O_h(\log z)`$, by the geometric subdivision used above, allowing the constant to depend also on $`C,\eta`$. The number of survivors for this $`m`$ is consequently $`\ll t V^{h\eta}/(\log t)^{1+h}+O(\sqrt t)`$. Choose $`K`$ to handle both the mean index and the same $`q^A`$ valuation allowance. Summation over at most $`V`$ choices of $`m`$ gives a main term $`O(t/(\log t)^{1+\rho})`$ with $`\rho=h-C(1+h\eta)>0`$. The total of the square-root remainders is $`O(t^{2/3})`$. Each base hitting a forbidden class consumes at least one valuation; as before, the number of such bases is $`O(\sqrt t+\log(2k))`$ in total. Summing reciprocals above $`T=\max(C',(1+\log(2k))^2)`$ gives a bounded sum. Mertens' theorem below $`T`$ proves the assertion.

For example, if all $`a_p+1\le C_0(1+\log p)^b`$ for fixed $`1\le b\lt2`$, then prime divisors with **composite** exponent successor have reciprocal sum $`O_{C_0,b}(1)+\log\log(2+\log(2k))`$. Take $`b\lt C\lt2`$, $`h=2`$ and absorb small primes. Every composite integer has two distinct divisors greater than one, including the integer itself. Thus on a putative counterexample in this range, prime exponent successors alone must account for $`\log\log\log n-o(\log\log\log n)`$ in reciprocal sum. The argument places no comparable bound on the prime successors.

The fixed-order forbidden residues come from [Yu](https://doi.org/10.5281/zenodo.24714397). The use of average starting points controls their sieve constants as the orders grow. Primes with exponents above every fixed power of their base, or with exponent successors having no small prime divisors, remain possible for the unrestricted conjecture.
