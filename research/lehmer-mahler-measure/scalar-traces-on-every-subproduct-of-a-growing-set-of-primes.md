# Scalar traces on every subproduct of a growing set of primes

Let $`H=X^{d/2}Q(X+X^{-1})`$ be monic, irreducible and reciprocal over the integers, with $`m=\log M(H)>0`$. Write $`D=\log(2d)`$ and $`X=\sqrt d\,D^3`$. For every sufficiently large $`d`$ there is a set of $`\lfloor\log D\rfloor`$ primes in $`[X,2X)`$ with the following simultaneous properties. Take any subset $`I`$ of at least two of these primes and put $`n=\prod_{p\in I}p`$, $`p_0=\min I`$.

* The full primitive norm $`S_n=|\mathop{\mathrm{Res}}(H,\Phi_n)|`$ has logarithm $`(1+o(1))nm`$. A fraction $`1-o(1)`$ of this logarithm comes from primitive traces at actual local degree-one places of $`\mathbb Q[T]/(Q)`$.
* One integer trace modulo $`b_n`$ realizes at least $`b_n-1`$ scalar words of exact period $`n`$ in each of the two reflection classes, with $`(p_0-1)\log b_n\ge(1-o(1))nm`$. The trace can depend on the subproduct.
* Over any single alphabet, all colors obtained by adding words from **any proper divisor periods** form a group of order at most $`\exp(o(nm))`$. Over $`\mathbb Q/\mathbb Z`$ their exact order at every $`n>1`$ is the norm of the proper cyclotomic factors, and their index is exactly $`S_n`$.

The errors are uniform in the polynomial, the chosen subproduct and its number of factors as $`d\to\infty`$. In particular the primitive contribution at each of these orders is required even when all of its proper-period tensors are available. The factor $`p_0-1`$ remains in the single-trace lower bound. [Near-linear scalar alphabets and exact periods](a-superpolynomial-scalar-alphabet-at-a-near-linear-period.md).

## Prime pool and exclusion of collisions in characteristic zero

There are $`K\gg X/\log^2 X`$ primes $`p\in[X,2X)`$ congruent to three modulo four for which every prime divisor of $`(p-1)/2`$ exceeds $`X^{1/5}`$. For completeness, sieve the odd integers $`(p-1)/2`$ at the odd primes. Divisibility by an odd squarefree $`r`$ selects one reduced class modulo $`4r`$ with relative density $`1/\varphi(r)`$ inside the given class modulo four. Bombieri–Vinogradov on the interval gives level $`X^{9/20}`$ for the absolute remainder sum. The densities $`1/(q-1)`$ give sieve dimension one. The lower linear sieve is positive at $`(9/20)/(1/5)=9/4>2`$, and its density product is comparable to $`1/\log X`$. [Lower linear sieve, Lemma 2.5](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/weighted-sieves-with-switching/986429394BA969687D48224E177E2F1C).

Call two primes incompatible when $`\gcd(p-1,\ell-1)>2`$. Each selected prime has at most six odd prime divisors of $`p-1`$ and each exceeds $`X^{1/5}`$. For each such divisor $`r`$ at most $`2X/r`$ candidates are one modulo $`r`$. Thus the pool has $`O(KX^{4/5})=o(d)`$ incompatible pairs.

Let $`\alpha_i`$ be the roots of $`H`$. Consider the orders of the nontrivial roots of unity $`\alpha_j/\alpha_i`$ that are squarefree products of pool primes. Each order $`L`$ has $`\varphi(L)\le d(d-1)`$: the root of unity belongs to $`\mathbb Q(\alpha_i,\alpha_j)`$, of degree at most $`d(d-1)`$. Hence $`L`$ has at most three primes since $`(X-1)^4>d(d-1)`$. Take a maximal collection of these supports with no prime in common. Raising all roots successively to the products in this collection reduces the degree by at least a factor two at every step, because relative orders of the next pair survive the previous coprime exponents. There are at most $`\log_2d`$ disjoint supports. Remove all their primes, at most $`3\log_2d`$ in total. The pool still has size $`K\gg X/\log^2X`$, renaming its size, and no nonempty subproduct $`L`$ now gives a zero rotation resultant
```math
      R_L=\left|\prod_{i,j}\prod_{1\ne\xi^L=1}(\alpha_j-\xi\alpha_i)\right|
       \le (Ld)^d e^{2(d-1)Lm}.
```
[Rotation determinant](scalar-colorings-at-prime-times-dyadic-lengths.md#bounding-the-norm-from-nonscalar-and-ramified-primes).

## Archimedean norms and small trace degrees

For orders from two through six pool primes put $`B=(2X)^6`$. Mark an order if a folded root of $`H`$ lies within $`B^{-2}`$ of a primitive root of that order. Folding replaces roots outside the unit disk by their inverses. The spacing of reduced fractions marks at most $`d`$ orders altogether. At each unmarked order in this range, Stewart's Lemma 2.3 gives $`\log|\Phi_n(w)|\ge-C\log B`$ for every folded root $`w`$. Its exponent depends only on the number of squarefree divisors of $`n`$, here at most $`64`$. Consequently $`\log S_n\ge\varphi(n)m-O(d\log B)`$. Dobrowolski's lower bound implies $`X^2m\gg dD^3`$, so the error is $`o(nm)`$ uniformly. For orders with seven or more factors we have $`n\ge X^7\ge d^{7/2}`$. Stewart's Theorem 1.1 gives $`\log S_n=(1+o(1))\varphi(n)m`$ uniformly there, by applying its threshold $`d^{3+o(1)}`$ at each fixed accuracy. [Stewart, Lemma 2.3 and Theorem 1.1](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/exceptional_units-5_0.pdf).

Suppose now that the $`s`$ primes in $`I`$ are pairwise compatible and $`s\ge3`$. For a rational prime $`q`$ with $`q\mid n`$ or $`q\not\equiv\pm1\bmod n`$, its cyclotomic decomposition group sends $`z=\zeta_n`$ to $`\xi z^{\pm1}`$, where $`\xi\ne1`$ has order dividing a product of at most $`\lfloor s/2\rfloor`$ of the primes in $`I`$. At a ramified prime use nontrivial inertia on its single component. At an unramified prime take a prime-order element in the nontrivial decomposition image modulo the global signs. In the order-two case its lift squares to one, since minus one is a nonsquare at each pool prime. The lift has component signs of both kinds. Inversion lets us take the less frequent sign as the support of the twist. For an odd order the cyclic decomposition group contains an element of that prime order. Pairwise compatibility allows the order to divide only one of the component group sizes.

Assign such a $`q`$ to one eligible product $`L`$. The valuations of $`H(z)`$ at the primes above $`q`$ equal those at the transformed argument. Reciprocity permits inversion, so the bad $`q`$-part of $`S_n`$ divides the $`q`$-part of $`R_L`$ by the local quotient argument. Discard also the contributions at the remaining primes where the trace root does not belong to $`\mathbb Q_q`$, at logarithmic cost at most $`2\log|\mathop{\mathrm{disc}} Q|`$. Denote the resulting genuine logarithm by $`G_n`$. [Degree-one discrimination](a-near-linear-period-bound-for-primitive-scalar-colorings.md#degree-one-primes-of-the-trace-field).

Summing over all eligible $`L`$ gives
```math
 0\le\frac{\log S_n-G_n}{nm}
 \le \frac{2^s d\log(dn)}{X^s m}
     +\frac{2^{s+1}d}{X^{\lceil s/2\rceil}}
     +\frac{d\log d+2(d-1)m}{nm}.
```
Indeed $`L/n\le X^{-\lceil s/2\rceil}`$. The right side tends uniformly to zero for all $`s\ge3`$: at $`s=3,4`$ the middle term is $`O(d/X^2)`$, and increasing $`s`$ by two reduces it by $`4/X`$. In the first term use $`1/m\ll D^3`$ and $`\log(dn)\ll(s+1)D`$. Finally $`\varphi(n)/n\ge1-s/X=1-o(1)`$ since the whole pool has at most $`O(X/\log X)`$ primes.

## One choice working for all subsets

For any $`s`$-element subset of the pool, put $`L=n/p_0`$. At each good $`q`$ and genuine trace, use the close pairs $`\alpha_i,\zeta_i`$ in a common local splitting field. Group them by $`\zeta_i^L`$ and retain one index of largest valuation in each group. Let $`C_n`$ be the sum of retained valuations weighted by $`\log q`$. Discarded indices with the same projected coordinate charge distinct ordered factors of $`R_L`$ or of $`|\mathop{\mathrm{disc}}H|`$ as in the two-prime proof. At fixed $`q`$ an index has positive distance valuation at only one prime-to-$`q`$ root of unity. Thus $`R_L`$ is charged at most once collectively for all $`n`$ that use it, and the discriminant is charged only once. This works even for incompatible sets. At every $`n`$ a maximizing scalar modulus satisfies $`C_n\le(p_0-1)\log b_n`$. [Scalar collision charge and exact degree-one embeddings](a-superpolynomial-scalar-alphabet-at-a-near-linear-period.md#charging-collisions-among-scalar-roots).

Choose a uniformly random set $`J`$ of $`t=\lfloor\log D\rfloor`$ primes in the pool. The expected number of incompatible pairs in it is $`O(t^2X^{4/5}/K)=o(1)`$. The probability that any marked order occurs as a subproduct is at most $`d(t/K)^2=o(1)`$, since each marked support has at least two elements and $`K\gg\sqrt d\,D`$.

For a uniform $`s`$-element set $`I`$, $`2\le s\le t`$, the mean of $`(G_n-C_n)/(nm)`$ is at most
```math
 \frac{\binom K{s-1}d\bigl(\log(d(2X)^s)+2(2X)^{s-1}m\bigr)
                     +\log|\mathop{\mathrm{disc}}H|}
      {\binom Ks X^s m}
 \ \ll\ \frac{s\,2^s d}{KX}.
```
The numerator sums the possible $`R_L`$ with $`s-1`$ prime factors and the extra discriminant. The inequality uses $`s\le K/2`$, $`1/m\ll D^3`$ and $`X\gg\sqrt d`$. Every $`s`$-subset position in $`J`$ has this uniform distribution. The expected sum of normalized losses over all subproducts of size at least two is therefore
```math
    O\!\left(\frac{d}{KX}\sum_{s=2}^t\binom ts s\,2^s\right)
       = O(t\,3^t D^{-4})=o(1).
```

For pairs one further average replaces the pointwise small-degree estimate at $`s\ge3`$. The total of $`\log S_n-G_n`$ over all compatible pairs is at most $`\sum_p\log R_p+2\log|\mathop{\mathrm{disc}}Q|`$. Here distinct two-prime orders have comaximal cyclotomic polynomials over $`\mathbb Z_q`$ even at the ramified primes. Set the loss to zero on incompatible pairs for this expectation. The expected sum of losses divided by $`nm`$ over pairs of the random set is
```math
  O\!\left(\frac{t^2\bigl(Kd\log(2Xd)+KdXm+d\log d+dm\bigr)}
                    {K^2 X^2m}\right)=o(1).
```
[Simultaneous two-prime divisibility](a-near-linear-period-bound-for-primitive-scalar-colorings.md#one-rotation-resultant-over-many-distinct-periods).

All losses are nonnegative. Markov's inequality gives a choice with total normalized loss $`o(1)`$, no incompatible pair, and no marked subproduct. At each selected order $`n`$ we obtain $`G_n\ge(1-o(1))nm`$ and $`(p_0-1)\log b_n\ge C_n\ge(1-o(1))nm`$. The complementary upper bound is
```math
           \log S_n\le \log|\mathop{\mathrm{Res}}(H,X^n-1)|
                         \le nm+d\log 2=(1+o(1))nm .
```
Every cyclotomic resultant is a nonzero integer. The last inequality follows by folding each conjugate into the disk in $`X^n-1`$. This proves the uniform assertions about primitive norms and scalar traces.

## What independent smaller periods contribute

Put $`U_n=(X^n-1)/\Phi_n`$. Over a cyclic alphabet $`A=\mathbb Z/b\mathbb Z`$ the colors on the $`n`$-cycle killed by both $`H`$ and $`U_n`$ form
```math
             \mathop{\mathrm{Hom}}\nolimits_{\mathbb Z}
                         \bigl(\mathbb Z[X]/(H,U_n),A\bigr).
```
A word $`w`$ defines the functional $`X^j\mapsto w_j`$. The annihilators impose the displayed relations, and $`U_n\mid X^n-1`$ gives periodicity. The maximum size of this group over $`b`$ is exactly $`|\mathop{\mathrm{Res}}(H,U_n)|`$, attained when $`b`$ is a multiple of the exponent of the finite source group. The same size holds for target $`\mathbb Q/\mathbb Z`$.

For every $`n>1`$ and every abelian alphabet, this is precisely the group generated by all $`H`$-colors of proper divisor periods. To see this, for each prime $`p\mid n`$ set $`A_p=X^{n/p}-1`$ and $`B_p=U_n/A_p`$. The polynomials $`B_p`$ generate the unit ideal over $`\mathbb Z[X]`$. Indeed, otherwise they would have a common zero in characteristic zero or in some prime characteristic $`q`$, by passing to a maximal ideal and its residue field. In characteristic $`q`$, reduction sends the primitive roots of order $`k`$ to roots of order equal to the prime-to-$`q`$ part of $`k`$. Every factor $`\Phi_k`$ of $`B_p`$ has $`k\mid n`$, $`k<n`$ and $`v_p(k)=v_p(n)`$. A common zero would have an order $`u`$ dividing the prime-to-$`q`$ part of $`n`$. If $`p\ne q`$ and $`v_p(u)<v_p(n)`$, it cannot be a zero of $`B_p`$. Thus $`u`$ must equal the whole prime-to-$`q`$ part. When $`q\mid n`$, a lift of this order with the full $`q`$-exponent would require the omitted $`k=n`$, so $`B_q`$ does not vanish. When $`q\nmid n`$ or in characteristic zero, an order missing no prime power would itself be $`n`$, also impossible.

Choose $`L_p\in\mathbb Z[X]`$ with $`\sum_{p\mid n}L_pB_p=1`$. If $`U_n w=Hw=0`$, then $`w=\sum_{p\mid n}L_pB_pw`$, and each summand is killed by $`H`$ and $`A_p`$. Conversely $`A_p\mid U_n`$ for each $`p`$. Consequently over $`\mathbb Q/\mathbb Z`$ the proper-period group has exact order $`|\mathop{\mathrm{Res}}(H,U_n)|`$ and exact index $`S_n`$ in the full group of $`n`$-periodic $`H`$-colors. The quotient is canonically the group of $`\Phi_n`$-killed $`H`$-colors. With $`R=\mathbb Z[X]/(H)`$, multiplication by $`U_n`$ embeds $`R/(\Phi_n)`$ into $`R/(X^n-1)`$ with quotient $`R/(U_n)`$, and dualizing into the divisible group $`\mathbb Q/\mathbb Z`$ is exact. The same two cardinality identities hold on every cyclic alphabet whose exponent is divisible by the exponent of $`\mathbb Z[X]/(H,X^n-1)`$. For all chosen subproducts the proper-period logarithm satisfies
```math
 \log|\mathop{\mathrm{Res}}(H,U_n)|
  =\log|\mathop{\mathrm{Res}}(H,X^n-1)|-\log S_n=o(nm).
```

This bounds combinations of colors with any scalar traces, even without imposing a reflection. To combine coprime parts, assign each prime power in the least common multiple of the chosen scalar moduli to one maximizing period and use the Chinese remainder theorem. At a fixed rational prime at most $`d`$ genuine close pairs occur across all primitive orders, so for every subcollection $`\mathcal A`$ this gives one common trace and pairwise coprime $`b'_n\mid b_n`$ satisfying
```math
               \sum_{n\in\mathcal A}\log b'_n
                      \ge\frac1d\sum_{n\in\mathcal A}G_n .
```
Here $`b_n`$ uses the maximum valuation at every prime, as in the two-prime construction. Some retained moduli may equal one. The proper-period bound applies to the combined words on the full cycle.

The local loss of $`p_0-1`$ can occur when every proper-coordinate rotation is a unit. For any product $`n`$ of at least two odd primes take a prime $`q\equiv1\bmod n`$ and a primitive $`n`$th root $`z\in\mathbb Z_q`$. Prescribe a reciprocal polynomial of degree $`p_0-1`$ with trace roots congruent to $`z^j+z^{-j}+q\bmod q^2`$ for $`1\le j\le(p_0-1)/2`$. Independently prescribe irreducibility of its reciprocal lift modulo two as in the matching example. It is noncyclotomic since $`\varphi(n)>p_0-1`$. The exponents $`\pm j`$ are distinct in each prime coordinate. Thus every ratio of distinct residue roots has order exactly $`n`$. Every $`R_L`$ for $`L\mid n`$, $`1<L<n`$, is a unit at $`q`$, and so is the discriminant. Yet $`v_q(S_n)=p_0-1`$ and the largest scalar precision is one. The example imposes no height constraint. [Construction of the integral input](a-superpolynomial-scalar-alphabet-at-a-near-linear-period.md#the-local-multiplicity-can-attain-the-projection-bound). [Finite decomposition and proper-period checks](verify_compatible_prime_subproducts.py).
