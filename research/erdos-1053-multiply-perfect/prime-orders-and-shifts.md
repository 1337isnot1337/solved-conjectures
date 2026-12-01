# Odd prime factors of exponent successors and shifted primes

Suppose $`\sigma(n)=kn`$ with $`k`$ integral, and put $`a_p=v_p(n)`$. Let $`S`$ be the union of the **odd** prime divisors of the integers $`a_p+1`$ for $`p\mid n`$. Define

```math
W=\prod_{\substack{p\mid n\\a_p\ {\rm odd}}}(p+1),
\qquad X=\log n,\qquad L=\log\log X.
```

**Theorem.** Fix $`H`$. Whenever $`\sum_{r\in S}1/r\le H`$, there is a $`c_H>0`$, independent of $`n`$ and its exponents, such that for all sufficiently large $`n`$,

```math
\log k\le (1-c_H)L+\sum_{q\mid W,\ q\le X}\frac1q+O(1).
```

In particular the conjectured estimate holds if the displayed sum for $`W`$ is $`o(L)`$. This includes all multiply perfect squares whose exponent successors have bounded total reciprocal sum of distinct odd prime factors. There is no bound on the individual exponents. On a sequence with $`k\ge c\log\log n`$ and bounded $`H`$, a positive fraction of the available reciprocal sum must instead come from primes whose **entire required valuation** is supplied by the shifts $`p+1`$.

There is also a quantitative conclusion for growing sets of orders. Write $`H=\sum_{r\in S}1/r`$ with no a priori bound. On a sequence of multiply perfect squares with $`k\ge c\log\log n`$, it is necessary that

```math
H\ge(1-o(1))\log L.
```

For a general multiply perfect number the same lower bound follows if $`\sum_{q\mid W,\ q\le X}1/q=L^{o(1)}`$ or is bounded. The argument below keeps track of the dependence on $`H`$.

### Where the entire valuation comes from

Consider any prime $`q\equiv3\pmod4`$ such that $`q\notin S`$ and no $`r\in S`$ divides $`q-1`$. Then

```math
v_q(\sigma(n))=v_q(W).
```

Indeed $`q`$ divides no exponent successor. A base congruent to 1 modulo $`q`$ therefore supplies no factor $`q`$. For any contributing base the order modulo $`q`$ divides both $`q-1`$ and its exponent successor. This order has no odd prime factor, and $`4\nmid q-1`$. It must be 2. Thus the base $`p`$ has odd exponent and $`p\equiv-1\pmod q`$. Conversely every such base contributes exactly $`v_q(p+1)`$ by lifting the exponent, since $`q\nmid a_p+1`$. A base equal to $`q`$ contributes zero on both sides. In particular, if $`q\mid n`$ then $`q^{a_q+v_q(k)}\mid W`$.

### A lower bound for primes avoiding the orders

We show that for *any* set $`S`$ of odd primes of reciprocal sum at most $`H`$, the primes $`q\le X`$ just described have reciprocal sum at least $`c_H\log\log X`$ for large $`X`$, uniformly even if $`S`$ varies with $`X`$.

First consider $`t\lt q\le2t`$. Sieve primes $`q\equiv3\pmod4`$ against $`q\equiv1\pmod r`$ for $`r\in S`$, $`r\le t^{1/K}`$. The product $`\prod_r(1-1/(r-1))`$ is bounded below by $`b_H=\exp(-3H)`$, since $`r\ge3`$. Fix an odd integer $`h`$ so large that $`\sum_{j>h}(2H)^j/j!\lt b_H/2`$, and fix $`K\ge10h`$. The Bonferroni lower bound through $`h`$ terms, weighting each prime by $`\log q`$, has main term at least $`t b_H/4`$. Indeed each squarefree product $`d`$ of selected moduli gives one reduced residue class modulo $`4d`$ by the Chinese remainder theorem, of main weight $`t/(2\varphi(d))`$. The tail of the product expansion is bounded by the indicated exponential series. The sum of the absolute endpoint errors is $`O(t/(\log t)^2)`$ by Bombieri–Vinogradov, since the moduli $`4d\le4t^{1/10}`$ are distinct. These estimates are uniform in $`S`$. [Vaughan's statement of Bombieri–Vinogradov](https://personal.science.psu.edu/rcv4/Bombieri.pdf)

This gives reciprocal sum $`\gg b_H/\log t`$ in each dyadic interval before the larger orders are removed. If $`r>t^{1/K}`$ divides $`q-1`$ in this interval, then $`r\lt q\le2r^K`$. Put

```math
B_K(r)=\sum_{\substack{r\lt q\le 2r^K\\q\equiv1\pmod r}}\frac rq.
```

The second-moment estimate below and Cauchy–Schwarz show that over **all** intervals up to $`X`$ these larger orders remove reciprocal sum at most

```math
\sum_{r\in S,\ r\le X}\frac{B_K(r)}r
\ll_K \sqrt{H(1+\log\log X)}.
```

Each $`q`$ removed occurs in a unique dyadic interval and is paid for by at least one pair in this sum. Removing the primes $`q\in S`$ costs at most $`H`$ more. Summing the lower bound over full dyadic intervals now proves the asserted positive proportion.

### The shifted-prime second moment

For each fixed $`K\ge1`$ we have $`\sum_{r\le X} B_K(r)^2/r\ll_K1+\log\log X`$, with $`r`$ prime. Here are the details that ensure the estimate applies uniformly to the varying set $`S`$.

For $`R\le r\lt2R`$ write $`q=ur+1`$. The possible $`u`$ satisfy $`u\le T=2(2R)^K`$, and $`r/q\le1/u`$. For distinct $`u,v\le T`$, the number of primes $`r`$ in the block for which both $`ur+1`$ and $`vr+1`$ are prime is

```math
\ll \frac{R}{(\log R)^3}\,G(u)G(v)G(|u-v|)+\sqrt R,
\qquad G(m)=\prod_{\ell\mid m}(1+C/\ell)
```

for an absolute constant $`C`$, with the product over primes. To verify this bound, sieve $`r,ur+1,vr+1`$ by primes up to a sufficiently small fixed power of $`R`$. At each $`\ell>3`$ outside $`uv(u-v)`$ exactly three residue classes are deleted, and elsewhere there are at most three. One can omit $`\ell\le3`$ and use just the zero class at exceptional primes. The normalization product is at least a constant times $`(\log R)^3/[G(u)G(v)G(|u-v|)]`$ by Mertens' theorem. The [upper sieve](reciprocal-sieve.md#uniform-upper-sieve) has uniform constants since at most three classes are used at each prime. This yields the claimed remainder independently of the coefficients. All three prime values exceed the sieve limit.

We have $`\sum_{m\le T}G(m)^3/m\ll\log(2T)`$. Expand $`G(m)^3`$ in squarefree divisors. The weight at a prime $`\ell`$ is $`(1+C/\ell)^3-1=O(1/\ell)`$, so its Euler product after dividing by the divisor converges. Also

```math
\sum_{1\le v\lt u\le T}\frac{G(u-v)^3}{uv}
\le\sum_{d\le T}\frac{G(d)^3}{d}\sum_{v\le d}\frac1v
\ll(\log(2T))^2.
```

The inner bound follows by telescoping $`1/[v(v+d)]`$. Hölder's inequality, applied to the three $`G`$ factors with weights $`1/(uv)`$, now bounds their weighted double sum by $`O((\log(2T))^2)`$. On the diagonal $`u=v`$ the bound $`\pi(2R)\sum_u1/u^2\ll R/\log R`$ suffices. Expanding the square and using $`\log(2T)\ll_K\log R`$ gives $`\sum_{R\le r\lt2R}B_K(r)^2\ll_K R/\log R`$. Divide by $`R`$ and sum over dyadic $`R`$ to obtain the second moment.

### Keeping track of a growing set of orders

For each fixed integer $`m\ge2`$, the same sieve calculation gives

```math
\sum_{r\le X}\frac{B_K(r)^m}{r}\ll_m(1+K)^m(1+\log\log X)
```

uniformly in $`K\ge1`$. To verify it, partition each tuple in the expansion according to its $`d\le m`$ distinct coefficients $`u_1,\ldots,u_d`$. Bound repeated factors $`1/u_i^j`$ by $`1/u_i`$. There are at most a constant depending on $`m`$ possible patterns. Outside primes dividing a coefficient or a pairwise difference, the $`d+1`$ linear forms have $`d+1`$ distinct roots. Omit the primes up to $`m+1`$. The same upper sieve gives $`O_m(R/(\log R)^{d+1})`$ times a product of factors $`G(u_i)`$ and $`G(|u_i-u_j|)`$, as well as an $`O_m(\sqrt R)`$ error. Here the constant in $`G`$ can depend on $`m`$. For any fixed integer power $`b`$, $`\sum_{v\le T}G(v)^b/v\ll_{m,b}\log(2T)`$ by the same squarefree expansion. Apply Hölder with as many factors as appear in the product. A coefficient factor uses that one-variable bound. A difference factor uses the two-variable telescoping estimate with power $`b`$, while all unused coordinates contribute ordinary harmonic sums. The weighted $`d`$-fold sum is therefore $`O_m((\log(2T))^d)`$. Since $`\log(2T)\ll(1+K)\log(2R)`$, both the main term and the weighted remainder are $`O_m((1+K)^m R/\log R)`$ on every block. This proves the moment bound.

The product over small orders is at least $`b=c_1 e^{-H}`$ for an absolute $`c_1>0`$, since $`-\log(1-1/(r-1))=1/r+O(1/r^2)`$ for odd primes. The Bonferroni tail is less than $`b/2`$ with an odd $`h\ll1+H`$ by the factorial bound $`j!\ge(j/e)^j`$. Take $`K=10h`$. In a dyadic interval the weighted prime lower bound is $`tb/4-O(t/(\log t)^2)`$, with absolute remainder since each modulus is used only once and the level stays below $`4t^{1/10}`$. One may sum this estimate even when its right side is negative. Its total reciprocal error over the intervals is bounded by an absolute constant. Hölder's inequality and the moment bound for the large orders now show that the reciprocal sum of the sifted primes below $`X`$ is at least

```math
c_2 e^{-H}L-C_m(1+H)^2(1+L)^{1/m}-H-O(1),
```

with $`c_2>0`$ absolute. If $`H\le(1-\epsilon)\log L`$, take a fixed $`m>2/\epsilon`$. The main term is at least $`c_2L^\epsilon`$ and dominates the errors. When $`k\ge c\log\log n`$, the Euler product permits only $`O_c(1)`$ missing reciprocal sum below $`X`$. All other sifted primes must divide $`W`$. This proves the stated necessary lower bound for the sum of the odd orders under either hypothesis on $`W`$.

### Applying the sieve to the multiplier

Every sifted prime up to $`X`$ that divides $`n`$ divides $`W`$ by the valuation identity. Therefore the missing prime divisors below $`X`$ have reciprocal sum at least $`c_H L-\sum_{q\mid W,\ q\le X}1/q`$. Mertens' theorem, the Euler product for abundancy, and the bound $`\sum_{p\mid n,\ p>X}1/p\le1/\log X`$ give the theorem.

For example, if $`n`$ is odd, at most $`\log k/\log2`$ of its primes have odd exponent because each contributes a factor of 2 to $`\sigma(n)=kn`$. If in addition those primes are at most $`X^D`$ for a fixed $`D`$, then $`\log(2W)\ll_D(1+\log k)\log X`$. The bound $`k\ll\log X`$ follows from the same Euler product. Splitting the prime factors of $`W`$ at $`\max(3,\log(2W))`$ and using Mertens gives $`\sum_{q\mid W}1/q\ll 1+\log\log(3+\log(2W))=o(L)`$. Thus the conclusion also applies with these hypotheses and bounded $`H`$. The unrestricted problem still permits a large set of odd prime factors of exponent successors and large shifted bases.

### When the product of the distinct odd orders is controlled

Put $`M=\prod_{r\in S}r`$. Suppose $`\log(2M)\le (\log X)^C`$ for a fixed $`C>0`$, and set $`T=\exp(L^3)`$ with $`L=\log\log X`$. Then

```math
\sum_{q\le X,\ q\nmid n}\frac1q+
\sum_{T\lt q\le X,\ q\mid W}\frac1q+o(1)
\gg_C \exp\!\left(\sum_{3\le r\le\log X,\ r\nmid M}\frac1r\right)
```

with primes in all three sums. In particular a multiply perfect square with $`k\ge c\log X`$ has bounded reciprocal sum of the odd primes below $`\log X`$ missing from $`M`$. The same holds when the displayed contribution of $`W`$ is bounded, for example if $`\log(2W)=o(T)`$. The hypothesis on $`M`$ includes a fixed bounded number of different exponent successors, since each is at most $`1+X/\log2`$.

To prove this, let $`z=(\log X)^{C+3}`$ and retain the orders up to $`z`$ in the lower Bonferroni sieve above. Their product of local factors is

```math
b=\prod_{r\mid M,\ r\le z}\left(1-\frac1{r-1}\right)
\gg \frac1{\log z}\exp\!\left(\sum_{3\le r\le z,\ r\nmid M}\frac1r\right).
```

This follows by taking logarithms, using $`-\log(1-1/(r-1))=1/r+O(1/r^2)`$ for odd primes, and applying Mertens' theorem. Use an odd truncation index $`h\ll 1+\log\log z`$ large enough that the exponential series tail in the earlier proof is less than $`b/2`$. For every dyadic interval $`(t,2t]`$ with $`T\le t\le X/2`$, all moduli $`4d`$ in the truncation are at most $`4z^h\le t^{1/4}`$ for sufficiently large $`X`$, since $`\log z=O_C(L)`$. Bombieri–Vinogradov bounds the sum of the absolute progression errors by $`O(t/(\log t)^2)`$. Thus the primes $`q\equiv3\pmod4`$ surviving all retained orders contribute $`\gg b/\log t`$ in reciprocal sum on each interval, since $`b\gg_C 1/L`$. Summation gives $`\gg bL`$ as $`\log\log T=3\log L=o(L)`$.

For the orders $`r>z`$, the reciprocal sum over all integers $`1+jr\le X`$ with $`j\ge1`$ is $`O(\log(2X)/r)`$. There are at most $`\log(2M)/\log z`$ such prime orders, so their combined loss is $`O(\log(2X)\log(2M)/(z\log z))=o(1)`$. The primes $`q>T`$ dividing $`M`$ themselves cost at most $`\log(2M)/(T\log T)=o(1)`$. The [exact valuation identity](#where-the-entire-valuation-comes-from) shows that every surviving prime which divides $`n`$ must divide $`W`$. This proves the estimate. The same count of prime divisors with $`M`$ replaced by $`W`$ verifies the example condition on $`W`$.

For a common odd length $`m`$, meaning $`n=u^{m-1}`$ with $`u`$ squarefree, we have $`W=1`$ and $`M`$ is the radical of $`m`$. A near-maximal multiplier therefore forces $`\varphi(m)/m\ll_c 1/L`$, since the omitted-prime reciprocal sum is bounded and the Mertens product up to $`\log X`$ has size comparable to $`L`$ after inversion. The [largest-prime inequality](common-exponent.md#multiple-copies-of-the-largest-prime) then requires $`\gcd(m,P-1)=m`$ and at least $`(1-O_c(1/L))m`$ elements of its root subgroup to be prime divisors of $`n`$ below $`P`$. Indeed $`m\ge X^\delta`$ in that argument, so $`\sqrt m\log m=o(m/L)`$, and a proper divisor of $`m`$ is at most $`m/2`$. A [coset-sum argument](common-exponent.md#cosets-of-roots-of-unity-exclude-the-odd-length-case) rules out these necessary conditions even for arbitrarily large $`P`$.
