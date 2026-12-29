# Smith invariants and primitive sections of reciprocal quadrinomials

Let $`0<a<b`$ be coprime and let $`A,B`$ be nonzero coprime rational integers with $`|A|\ne|B|`$. Suppose the monic irreducible reciprocal polynomial $`H`$ of a nontorsion algebraic unit $`\alpha`$ divides
```math
       F(X)=A(1+\epsilon X^{a+b})+BX^a(1+\epsilon X^{b-a}),
       \qquad \epsilon\in\{1,-1\}.
```
Set $`E=\mathbb Q(\alpha)`$, $`O=\mathbb Z[\alpha]`$, $`d=\deg H`$, $`N=a+b`$, $`M=b-a`$ and $`g=\gcd(N,M)\le2`$. The original four-term factor problem includes these reciprocal hosts. [Reduction to reciprocal quadrinomials](reciprocal-factors-in-finite-rank-torus-models-of-sparse-polynomials.md).

The periodic or antiperiodic modules $`O/(1+\epsilon\alpha^N)`$ and $`O/(1+\epsilon\alpha^M)`$ have the same Smith invariants apart from uniform factors $`|B|`$ and $`|A|`$, respectively. At most $`g`$ of the common invariants exceed one. The primitive quotients at divisors of $`2a`$ and $`2b`$ satisfy a different bound, even at ramified primes. For example, when $`n>2`$ divides $`a`$, the integer $`A+B`$ kills the whole primitive quotient at order $`n`$.

For $`n>2`$ put $`z=\zeta_n`$, $`t=z+z^{-1}`$, $`S_n=\mathbb Z[z]`$, and write $`H=X^{d/2}Q(X+X^{-1})`$. The real primitive ring is $`D_n=\mathbb Z[t]/(Q(t))`$. If one powered root $`z^a`$ or $`z^b`$ has order three, four or six, all local parts of $`D_n`$ are cyclic except possibly at one specified prime. An infinite four-term family has only the exceptional prime, with unbounded additive rank and no nontrivial scalar modulus at all.

Here a scalar modulus is an integer $`c`$ admitting $`u\bmod c`$ with $`Q(u)=\Psi_n(u)=0\bmod c`$, where $`\Psi_n`$ is the minimal polynomial of $`t`$. Equivalently, there is a unital ring map onto $`\mathbb Z/c\mathbb Z`$. A cyclic additive finite unital ring of order $`c`$ is itself this scalar ring, since its additive exponent equals the additive order of its identity. Such a congruence does not assert that $`Q`$ has a root in the corresponding field of local rational numbers. [Fixed-polynomial scalar theorem](one-modular-trace-captures-the-reflected-coloring-rate.md). [Arbitrarily deep congruences without a degree-one place](arbitrarily-precise-scalar-traces-without-a-matching-degree-one-place.md).

## The two Smith forms

Write $`U=1+\epsilon\alpha^N`$ and $`V=1+\epsilon\alpha^M`$. Bézout for $`A,B`$ and $`AU=-B\alpha^a V`$ give $`T=U/B\in O`$ and
```math
         U=BT,\qquad V=-A\alpha^{-a}T,\qquad (U,V)=(T).
```
Here $`\alpha^{-1}\in O`$ by the unit constant coefficient of $`H`$. All three elements are nonzero. The following identities are identities of ideals in the order, with no maximal-order assumption:
```math
 (T)=
 \begin{cases}
  (\alpha^g-1),&\epsilon=-1,
  \\ (\alpha^g+1),&\epsilon=1,\ N/g,\ M/g\ \text{both odd},
  \\ (2,\alpha^g-1),&\epsilon=1,\ N/g,\ M/g\ \text{of opposite parity}.
 \end{cases}
```
Indeed let $`y=\alpha^g`$, $`u=N/g`$, $`v=M/g`$. In the quotient by the two generators $`y^u=y^v=-\epsilon`$. As $`u,v`$ are coprime, Bézout exponents recover $`y`$ from these values. For $`\epsilon=-1`$ this gives $`y=1`$. If $`\epsilon=1`$ and both exponents are odd, every Bézout pair has odd sum, giving $`y=-1`$. With opposite parity, comparing $`(y^u)^v`$ and $`(y^v)^u`$ gives $`2=0`$, and then $`y=1`$. In every case the resulting relations also imply the original two.

Let $`s_1\mid\cdots\mid s_d`$ be the positive Smith invariants of multiplication by $`T`$ on $`O`$. Multiplying its matrix by a rational integer scales each invariant by the integer's absolute value. Multiplication by a unit is integrally invertible. The two lists for $`U,V`$ are consequently $`(|B|s_i)`$ and $`(|A|s_i)`$. The quotient by $`T`$ is generated additively by at most $`g`$ elements by the monic relation in $`\alpha`$ in each case. In the last case every $`s_i`$ divides two. These are the integral cokernels of the corresponding periodic or antiperiodic companion-matrix operators.

When $`N`$ is an odd prime, $`g=1`$ and the other exponent is odd. Cancelling the common principal ideal in $`U=BT`$ shows that $`\Phi_N(\alpha)O=BO`$ for $`\epsilon=-1`$, and $`\Phi_{2N}(\alpha)O=BO`$ for $`\epsilon=1`$. Thus the entire primitive quotient at that order is $`O/BO`$, with every Smith invariant equal to $`|B|`$. For odd prime $`M`$, the same argument gives the corresponding quotient $`O/AO`$. These equalities include the prime of the conductor.

## The two power orders

Let $`u=\alpha^a`$, $`v=\alpha^b`$ and $`\Delta=A^2-B^2`$. Direct expansion gives
```math
   \epsilon(B+Au)v=-(A+Bu),\qquad (B+Au)(B+\epsilon Av)=-\Delta.
```
In particular $`u,v`$ are rational functions of one another, and $`\mathbb Q(u)=\mathbb Q(v)=E`$ by Bézout in $`a,b`$. The field norms of both displayed factors thus have no prime divisors outside $`\Delta`$. Applying the characteristic polynomial to multiplication by $`B+Au`$ gives its inverse in $`\mathbb Z[1/\Delta,u]`$, and the same argument applies to $`B+\epsilon Av`$ in the other power order. Both $`u,v`$ are units of their individual orders. Thus
```math
      O[1/\Delta]=\mathbb Z[1/\Delta,\alpha^a]
                 =\mathbb Z[1/\Delta,\alpha^b].
```
For instance if $`q\mid ab`$ and $`q\nmid\Delta`$, Frobenius on the finite algebra $`O/qO`$ is surjective, since a power of $`\alpha`$ with exponent divisible by $`q`$ generates it. Hence the algebra is reduced, and $`q\nmid\mathop{\mathrm{disc}} H`$. More generally distinct root labels have the same collision precisions for $`\alpha,\alpha^a,\alpha^b`$ away from $`\Delta`$: each is an integral polynomial over $`\mathbb Z[1/\Delta]`$ in either of the other two.

Let $`t_\alpha=\alpha+\alpha^{-1}`$ and $`C_j(t_\alpha)=\alpha^j+\alpha^{-j}`$. Each order $`\mathbb Z[\alpha^j]`$ for $`j=1,a,b`$ has a free basis $`1,\alpha^j`$ over $`\mathbb Z[C_j(t_\alpha)]`$. The quadratic equation spans, and the nontrivial inversion automorphism of $`E`$ proves independence and identifies the fixed elements with the base ring. Taking invariants after inverting $`\Delta`$ gives
```math
 \mathbb Z[1/\Delta,t_\alpha]=
 \mathbb Z[1/\Delta,C_a(t_\alpha)]=\mathbb Z[1/\Delta,C_b(t_\alpha)].
```

## Integer exponents for full collections of primitive sections

Fix $`s=\pm1`$ and let $`K`$ be any nonempty product of distinct $`\Phi_n`$ with $`n>2`$ and $`\Phi_n\mid X^a-s`$. Then the additive group of $`\mathbb Z[X]/(K,H)`$ is killed by $`A+sB`$. With $`\Phi_n\mid X^b-s`$ it is killed by $`A+\epsilon s B`$. The bound applies to a complete collection of orders in the same sign choice at once, including all primes dividing those orders.

For the first statement work in $`S=\mathbb Z[X]/K`$, writing $`x`$ for the image of $`X`$. This is a unit since $`x^a=s`$. Bézout gives $`S=\mathbb Z[x^b]`$, using the finite order of $`x`$ to remove any negative exponents. Therefore $`S/(1+\epsilon s x^b)`$ is a cyclic additive group, since its generator as a ring becomes $`\pm1`$. It is finite: a complex common root would have order dividing $`2a`$ and $`2b`$, hence at most two. In $`S`$ the host becomes $`F=(A+sB)(1+\epsilon s x^b)`$. The image of multiplication by $`A+sB`$ on $`S/(F)`$ is cyclic, as it is an image of $`S/(1+\epsilon s x^b)`$. The same is true on the quotient $`S/(H)`$.

Each $`\Phi_n`$ here has even degree and is reciprocal, so $`K=X^e k(X+X^{-1})`$ with $`k`$ monic of degree $`e`$. Eliminating $`T=X+X^{-1}`$ identifies $`S`$ with the free quadratic algebra, with basis $`1,x`$, over $`\mathbb Z[T]/k`$ defined by $`x^2-Tx+1=0`$. As $`H=x^{d/2}Q(T)`$, the additive group $`S/(H)`$ consists of two copies of the same finite abelian group. Its image under any integer also has this property; a double copy can be cyclic only if it vanishes. This proves the stated annihilation. For the second statement the specialization at $`x^b=s`$ is $`F=(A+\epsilon sB)(1+\epsilon s x^a)`$, so the same proof applies.

## When a projected primitive root has quadratic degree

Suppose $`z^b`$ has order $`r=n/\gcd(n,b)`$ in $`\{3,4,6\}`$. Put $`q_*=3,2,3`$ for these respective values. For every prime $`q\ne q_*`$ the entire $`q`$-primary part of $`D_n`$ is cyclic. This also holds at $`q_*`$ if $`q_*\nmid\Delta`$. Thus away from a single prime the true scalar modulus equals the full real primitive norm. The assertion is symmetric in which of the two powers has quadratic degree, by exchanging coefficients of the two middle terms, or replacing $`B`$ by $`\epsilon B`$ when interchanging $`a,b`$.

For $`q\nmid\Delta`$, use the trace-order equality: in the quotient $`D_n`$ the generator $`C_b(t)`$ becomes the rational integer $`z^b+z^{-b}`$. After localization the ring is therefore generated by its identity. This argument applies also when either projected order is one or two.

For $`q\mid\Delta`$ put $`v=z^b`$, $`u=z^a`$, $`c=v+v^{-1}\in\{-1,0,1\}`$ and work over $`\mathbb Z_q`$. The coefficients $`L=A+\epsilon Bv`$ and $`K_0=B+\epsilon Av`$ of $`F(z)=L+K_0u`$ have the same norm
```math
           A^2+B^2+\epsilon ABc .
```
Since $`B\equiv\pm A\bmod q`$ and both are units, this norm is a unit unless $`q=q_*`$. If it is a unit then both coefficients are invertible in $`I=\mathbb Z_q[v]`$. In $`S_n/(H(z))`$ over $`\mathbb Z_q`$ the relations $`u=-L/K_0`$ and $`u^{-1}=-K_0/L`$ express both in the image of $`I`$. Bézout recovers $`z`$ from $`u,v`$, so the full quotient has at most two additive generators over $`\mathbb Z_q`$. It is two copies of the local real quotient $`D_n`$, which is consequently cyclic. All cyclic local scalar maps can be combined by the Chinese remainder theorem.

Even at the exceptional prime, $`q_*D_n`$ localized there is cyclic. If the displayed norm is a nonunit, $`I`$ is the ramified quadratic integer ring with uniformizer $`\pi=v-\sigma`$, where $`\sigma=1,-1,-1`$ for orders $`3,4,6`$, respectively. Indeed $`|N(v-\sigma)|=q_*`$. Expand $`K_0=B+\epsilon A\sigma+\epsilon A\pi`$. Its integer constant term is divisible by $`q_*`$, hence has local uniformizer valuation at least two, while the linear term has valuation one. The same holds for $`L`$. Thus $`L/\pi`$ and $`K_0/\pi`$ are units. The preceding argument shows that $`S_n/(F(z)/\pi)`$ localized at $`q_*`$ has at most two generators. Multiplication by $`q_*`$ maps this module onto the image of $`q_*`$ on $`S_n/(H(z))`$, since $`q_*/\pi`$ is integral. The double-copy argument shows that $`q_*D_n`$ is cyclic locally.

In particular all but the largest nonunit elementary divisor at $`q_*`$ equal $`q_*`$. If the largest is $`q_*^e`$ with $`e\ge2`$, the ring acts on the cyclic group $`q_*D_n`$ of order $`q_*^{e-1}`$. Its endomorphism ring is $`\mathbb Z/q_*^{e-1}\mathbb Z`$ and integer multiplications are in the image. This produces an actual scalar congruence of precision at least $`e-1`$, including when the primitive cyclotomic ring ramifies. For example at $`n=3s`$, $`3\mid a`$, $`s\mid b`$, $`\gcd(3,s)=1`$, and $`3\nmid\Delta`$, the full real norm is one scalar modulus for every $`s>1`$.

## One exceptional prime carries arbitrarily large rank

For primes $`p>5`$ congruent to five modulo twelve, set
```math
 F_p=X^{p+3}+2X^p+2X^3+1,\qquad n=3p .
```
There is a monic irreducible reciprocal noncyclotomic factor $`H_p`$ such that its real primitive ring at $`n`$ is an $`\mathbb F_3`$-vector space of dimension at least $`(p-1)/6`$. Its only scalar modulus is one. These are bounded-measure unit factors: $`M(H_p)\le M(F_p)`$ and $`M(F_p)\to2`$.

At a primitive $`3p`$th root $`z`$ put $`u=z^3`$ and $`v=z^p`$, of respective orders $`p`$ and three. Since $`1+v+v^2=0`$,
```math
                 F_p(z)=(2+v)(u-v^2).
```
The second factor is a unit, as $`u/v^2`$ has order $`3p`$ and $`\Phi_{3p}(1)=1`$. The first generates the unique prime over three in $`\mathbb Q(v)`$, and remains of valuation one at each prime above three in the compositum with $`\mathbb Q(\zeta_p)`$, unramified at three. Its absolute norm in the compositum is $`3^{p-1}`$. Every factor contributing to this norm gives an elementary three-group because $`3/(2+v)`$ is integral.

No cyclotomic factor of $`F_p`$ contributes. The cyclotomic resultant formula permits only orders with prime-to-three part $`p`$. The only candidate of degree at most $`p+3`$ is $`p`$ when $`p>5`$, and at a primitive $`p`$th root $`w`$ one has $`F_p(w)=3(1+w^3)\ne0`$. Also complex conjugation fixes each prime over three in the compositum. On the $`p`$-coordinate, $`(3/p)=-1`$ by quadratic reciprocity, so $`-1`$ is a power of three modulo $`p`$. On the cubic-root coordinate the whole order-two Galois group is inertia. Hence global conjugation belongs to the decomposition group. A nonreciprocal irreducible factor and its distinct inverse would have equal valuations at that same prime, contradicting valuation one if either contributed. All the contribution therefore comes from reciprocal irreducibles.

There are at most three noncyclotomic factors counted with multiplicity. For a real parameter $`0\le t<1`$, Rouché's theorem on the unit circle applied to $`X^p(X^3+2)+t(2X^3+1)`$ gives exactly three exterior roots, since the two cubic factors have equal absolute values on the circle. At $`t=1`$ at most three remain strictly exterior. Every nontorsion monic integer factor with unit constant coefficient needs an exterior root by Kronecker. Moreover on small disjoint circles about the three roots of $`X^3+2`$, all strictly exterior, the polynomial divided by $`X^p`$ converges uniformly to $`X^3+2`$ as $`p\to\infty`$. Their product of moduli tends to two, proving the measure limit. There are infinitely many primes in the specified progression by Dirichlet's theorem.

Since the full group has order $`3^{p-1}`$ and every contributing reciprocal factor gives two copies of its real quotient, some such real quotient has dimension at least $`(p-1)/6`$. In characteristic three a primitive $`3p`$th cyclotomic root reduces to one of order $`p`$. Its trace cannot lie in $`\mathbb F_3`$: otherwise the root lies in $`\mathbb F_9^\times`$, of order eight. Thus already reduction modulo three prevents any scalar congruence, despite the exponential absolute norm.

The [PARI/GP verifier](verify_reciprocal_quadrinomial_sections.gp) checks the two Smith forms, the order indices, the primitive annihilators, the exceptional primary groups and the explicit family.
