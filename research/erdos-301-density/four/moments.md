# The projection estimate with missing edges

[Sampling construction](packing.md) · [Rounding](matching.md) · [Checks](check_four.py)

We prove [equation (11)](packing.md#4-reducing-to-a-second-moment) for each root. The estimates start as in [the general-coefficient argument](../transfer/sampling.md#4-intersections-of-projections). The difficulties here are primes on the whole set or on a triple, and the possible loss of one independent logarithmic restriction.

## 1. Two assignments

Relabel the root $0$. The other positions are $1,2,3$. Let $F$ be the edges among these three, $X=x_{\bar0}$ and $E=U_0=X\prod_{e\in F}x_e$. The primes of $D=W/E$ are exactly those on marks containing $0$. For $1\le j\le3$,

```math
 U_j=\left(\prod_{M\ni0,\ j\notin M} x_M\right)
 \prod_{e\in F:\, j\notin e}x_e.
 \tag{1}
```

In the square of the projection bound consider assignments $a,a'$ to the same $D$, with exponents $K,K'$. The prime symbol indicates the second assignment. A common triple $m$ requires

```math
 \lambda_j=U'_j/U_j\asymp 2^{K'-K}\quad (1\le j\le3).
 \tag{2}
```

Thus each pair of assignments permits $O(H)$ exponent pairs, and the logarithms of the $\lambda_j$ must agree up to bounded errors.

For the diagonal $a=a'$, use [the one-equation upper bound](packing.md#solution-counts). Its contribution is at most a constant times

```math
 H^3\sum_D \rho(D)\sum_{a}\pi_D(a)^2 E F_C(DE)=o(1).
```

Indeed (9) of the construction and its second support condition give $`\pi_D(a) E\ll H^{-3.05} F_C(DE)`$. For $`1\le |n|\le T^{O(1)}`$ one has $`F_C(n)\ll(\log H)^{O(1)}`$, by Mertens' prime sum up to $H^2$ and the bound $O(H)$ on the number of remaining primes.

Write $`\Delta_{jl}=U_j U'_l-U_l U'_j`$. If all minors vanish, the assignments in a nonempty intersection are identical. In fact the ratios $U_j/U_l$ identify each label at primes of $D$. Their three valuations in (1) are binary and have minimum zero, so the differences recover them, even for the whole-set mark. Off $D$ a free edge gives a single one at the omitted free position. Thus all free edges are recovered too, and $U_j=U'_j$ for $j=1,2,3$. Finally the two equations with the same free triple give $Xm_0=X'm'_0$. The root integers have no prime divisors up to $T$, so $X=X'$.

Assume henceforth $a\ne a'$, and take $f$ a pair of free vertices with $\Delta_f\ne0$, not necessarily an edge. For $e\in F$ put $d_e=\gcd(x_e,x'_e)$. At primes of $d_e$ the two integrality congruences on the free variables use just the endpoints of $e$. Since those variables are units there,

```math
 d_e\mid\Delta_e .
 \tag{3}
```

Importantly $\Delta_e$ uses neither $x_e$ nor $x'_e$. Put $`d_*`$ equal to the product of primes shared by $X,X'$ at which the congruences are proportional. These primes divide every minor, which is independent of $X,X'$. Put $`d=d_*\prod_{e\in F}d_e`$.

The intersection bound is

```math
 \sum_{m\in V(a,K)\cap V(a',K')}\frac1{m_1 m_2 m_3}
 \ll \frac{d}{E E' H^5} F_C(DEE')
       \prod_{\substack{p\mid\Delta_f\\p\nmid DEE'}}(1+C/p).
 \tag{4}
```

Indeed the integrality conditions have density at most a constant times $d/(EE')$. Different free marks have different supports at a shared prime and give independent rows there. Repeated marks give a factor $p$ over the independent bound exactly when the rows are proportional, as accounted for in $d$. At primes outside $DEE'$ above $P$ the three coordinate and two root hyperplanes are distinct unless all minors vanish modulo that prime. Drop the unit tests at the exceptional primes and bound their loss by the products in (4). The same [box sieve](../ordinary/second-moment.md#1-elementary-sieving) as in the construction applies with two equations. The period of integrality and its square lifts is bounded by a fixed power of $T$ as before. Intersecting the two ranges only shortens the free box, and we can use the full first box for the upper bound.

The square in [equation (10)](packing.md#4-reducing-to-a-second-moment) contributes $H^6 EE'$, and the possible exponent pairs cost $O(H)$. In view of (4) we must show that the expectation of

```math
 d F_C(DEE')\prod_{\substack{p\mid\Delta_f\\p\nmid DEE'}}(1+C/p)
 \tag{5}
```

on the indicated off-diagonal intersections is $O(H^{-2})$. The probability weights are $`\rho(D)\pi_D(a)\pi_D(a')`$, retaining the support restrictions and any necessary conditions for intersection.

## 2. Upper sums and exceptional prime factors

Condition first on $D$ and both labelings there. Denote the free marks by $`i\in F\cup\{*\}`$, with $`x_*=X`$, $`r_*=r_{\bar0}`$. Factor $x_i=d_i u_i$ and $x'_i=d_i v_i$ using the divisors above. For the star index $`u_*,v_*`$ can still share primes. With the factor $d F_C(DEE')$ included, (9) of the construction bounds the conditional weights on the free marks by a constant times

```math
 H^{-2\beta} F_{C'}(D)
 \prod_{i\in F\cup\{*\}}
 \frac{r_i^{2\omega(d_i)} F_{C'}(d_i)}{d_i}
 \frac{r_i^{\omega(u_i)} F_{C'}(u_i)}{u_i}
 \frac{r_i^{\omega(v_i)} F_{C'}(v_i)}{v_i}.
 \tag{6}
```

Here and below constants in $F$ may be increased. We can drop coprimality constraints for independent upper sums after using them to impose congruences. Each $u_i$ or $v_i$ costs $O(H^{r_i})$ by an Euler product over squarefree numbers supported on $`(P,T]`$. Each $d_i$ costs $`O(H^{r_i^2})`$. Since $`\sum_i r_i=\beta`$, the normalizing powers cancel the first costs. The total unconstrained bound is $`O(H^{\sum_i r_i^2}F_{C'}(D))`$, where $`\sum_i r_i^2\lt 1`$. The factor on $D$ has bounded expectation by the convergent product of $1+O(1/p^2)$. During negligible exclusions we can bound any remaining $F$ factors by a fixed power of $\log H$.

Take $A=100$. If $\Delta_e\ne0$ then, except for a contribution $o(H^{-2})$, every prime of $d_e$ is at most $H^A$. Indeed a larger prime there divides the fixed nonzero $\Delta_e$ when all other factors are held fixed. By (3) its summed weight is $O(H^{1-A})$ since that integer has $O(H)$ prime divisors. Multiply by the unrestricted sums from (6). For $`d_*`$ the same argument always applies, using any nonzero minor.

If $F$ is connected this excludes all partial equalities of the $\lambda_j$. Indeed, if two but not all three agree, there is an edge from their class to the remaining vertex. The prime above $T^{3/5}$ assigned to that edge appears in exactly one of the two corresponding $U_j$ in the class. The equality of ratios forces the same prime to occur with that same edge label in the other assignment by (1), since it lies outside $D$. This contradicts the exclusion on the shared primes of that edge, whose endpoints have different $\lambda$ values.

Here are common details for cases where each $\Delta_e$ for $e\in F$ is nonzero.

* The primes of $d$ can all be taken at most $H^A$. In the last product of (5) primes above $H^A$ cost only a bounded factor by the same divisor count. Expand that product over squarefree $z$ coprime to $DEE'$ dividing $\Delta_f$, with weights $`C^{\omega(z)}/z`$.
* Put $\xi=1/250$. We can assume $`M=dz\le2^{H^\xi}`$. Indeed insert $`(dz/2^{H^\xi})^{1/(A\log H)}`$ for the larger terms. At the relevant primes the additional factor per prime is at most $e$. The $d_i$ and $z$ Euler products over primes up to $H^A$ are at most powers of $\log H$ even with this change. The remaining power of $2$ beats every power of $H$.
* We use the following progression estimate on a dyadic interval $[L,2L)$ at the sizes below. If $M\le L^{1/4}$ and $u$ is a unit modulo $M$, then
  $`\sum_{L\le p\lt 2L,\ p\equiv u\bmod M}1/p\ll 1/(\varphi(M)\log L)`$.
  This follows, for instance, from the [progression sieve](../ordinary/second-moment.md#1-elementary-sieving) applied with the scale $T$ there equal to $2L$ and a modulus of exponent at most $1/4$. To spell out the exponent allowance, sieve the progression of length comparable to $L/M$ by primes up to $L^\epsilon$ not dividing $M$, for a sufficiently small absolute $\epsilon$. The block truncation there has total period and number of terms bounded by fixed powers of $L^\epsilon$. The interval length is at least $L^{3/4}$, so its reciprocal times those fixed powers is negligible. The surviving fraction is $O(M/(\varphi(M)\log L))$ by Mertens, giving the asserted bound.

## 3. Connected free graph

Here $F$ is a path of length two or a triangle. Hold out the prime $q_e>T^{3/5}$ of $x_e$ for each edge of $F$. It belongs to $u_e$ in (6). Fix all other factors, including the quotients $u_e/q_e$. These primes have weights $O(1/q_e)$ apart from the remaining factors in (6). The comparisons (2) give two independent linear constraints up to bounded errors on their logarithms. Indeed each prime occurs in just one different $U_j$, and either two or three coordinates can be varied. Thus there are only $O(H^{|F|-2})$ dyadic boxes, fixing the indices outside a nonsingular minor first.

For each $d_e$, the congruence in (3) prescribes a ratio of the two $U$ entries at the endpoints of $e$, which are units there, as are the corresponding primed entries. At least one other edge of $F$ omits exactly one of these endpoints, so fixing all but its prime gives at most one unit class for that prime. A congruence on $\Delta_f$ has the same property modulo $`d_*`$ and $z$, since the varying primes cover at least two of three coordinates. Those moduli are coprime to the free and primed entries involved. The moduli $`d_e,d_*,z`$ are pairwise coprime. Hence there are at most $`\varphi(M)^{|F|-1}`$ allowed tuples of unit classes modulo $M$ by the Chinese remainder theorem. The progression estimate gives a total for the held primes of at most

```math
 O\left(H^{|F|-2}\varphi(M)^{|F|-1}
        (\varphi(M)H)^{-|F|}\right)
 =O\left(\frac1{H^2\varphi(M)}\right).
```

The sums over the remaining parts of $u_i,v_i$ cancel $H^{-2\beta}$, and $1/\varphi(M)$ makes the sums over $d_i,z$ bounded by convergent Euler products. Averaging $F_{C'}(D)$ proves the required bound for (5).

## 4. The degree-three root of a triangle with a pendant edge

This is the only remaining rooted shape. Use the labeling of [the prefix conditions](packing.md#the-prefix-conditions). Here $F$ has just the edge $12$. Write $b=r_{12}=0.22$ and $h=1.07$. At primes of $D$ write $\delta,\delta'$ for the two labels' values defined there. Now $U_1/U_2$ depends only on these $\delta$ values. The factor $x_{12}$ occurs only in $U_3$ among the three free entries. We need both comparisons of logarithms in (2).

Write $L_j=2^{H/2^j}$, $`j_0=\lfloor 0.99\log_2 H\rfloor`$. Thus $`H^{0.01}\le\log_2 L_{j_0}\lt 2H^{0.01}`$. We use the following consequence of [the first prefix condition](packing.md#the-prefix-conditions). Given the first labeling on $D$, the probability that the second agrees on the $\delta$ values above $L_j$ is at most

```math
 \prod_{\substack{p\mid D\\p>L_j}}s_{\delta(p)}
 \le e^{C_0}2^{-hj}.
 \tag{7}
```

Indeed these second labels have their original conditional law in the upper sum and we may drop their support restrictions. This bound also holds for $j=0$.

### 4.1. A change of value above the cutoff

Suppose some prime of $D$ above $L_{j_0}$ has $\delta'\ne\delta$. Then $\Delta_{12}\ne0$, by unique factorization. Take $f=12$ in (5), and use all exclusions of Section 2. In particular $`M=d_{12}d_*z\le 2^{H^\xi}`$ and $M\mid\Delta_{12}$. All four entries $U_1,U_2,U'_1,U'_2$ are units modulo $M$.

Let $q$ be the largest prime where the value changes, in $`(L_{j+1},L_j]`$ for $0\le j<j_0$. Hold out $q$ with its two labels fixed, and also the prime $p>T^{3/5}$ on $x_{12}$, which lies in $u_{12}$. The comparison of $\lambda_1,\lambda_2$ in (2) gives only boundedly many dyadic intervals for $q$, since its exponent in their ratio is $\pm1$ or $\pm2$. The congruence modulo $M$ fixes that same power of $q$ modulo $M$, allowing at most $`2^{\omega(M)}`$ unit classes. Neither restriction uses $p$. Once $q$ is fixed, comparison with $\lambda_3$ gives boundedly many dyadic intervals for $p$, which occurs in $\lambda_3$ to exponent $-1$.

To make the summation explicit, at $q$ the law $\rho(D)$ costs $1/q$ relative to the absent prime, and at $p$ the upper sum (6) costs $O(1/p)$. Removing these prime factors leaves the same upper weights up to a constant. For $q$ we can sum over $D/q$ using its original product law, dropping the absence condition after summing the primes. The prefix in (7) uses only primes above $L_j$, so its probability estimate is unaffected by removing $q$ or fixing its two labels. The factor $F_{C'}(D/q)$ does not depend on the labels. We first sum $p$, then $q$, then the remaining factors and labels. The progression estimate applies since $`\log M=O(H^{0.004})`$ and $`\log q\gg H^{0.01}`$. The bound for the two primes including the prefix probability is

```math
 \ll 2^{-hj}\frac1H
            \frac{2^j\,2^{\omega(M)}}{H\varphi(M)} .
```

The finite sums over the labels cost only a constant. The sum over $j$ converges uniformly since $h>1$. As in Section 3 the $u_i,v_i$ sums cancel the normalization. The sums over $d_i,z$ still converge with the extra factor $`2^{\omega(M)}`$, and averaging $F_{C'}(D/q)$ is bounded. This proves the required $O(H^{-2})$ estimate in this case.

### 4.2. Agreement of values above the cutoff

Now assume agreement of $\delta$ above $L_{j_0}$. Here $\Delta_{12}$ might vanish and even the largest prime on $x_{12}$ could be shared, canceling in $\lambda_3$. We use a second test for the original assignments. Say a prime **changes** if it belongs to $D$ with different full labels or lies in exactly one of $x_{12},x'_{12}$. Changes only involving $X,X'$ are ignored, since these factors do not occur in (1).

We retain the Section 2 exclusion for $`d_*`$ by using any nonzero minor. In the original probability sum we may therefore bound (5), up to a power of $\log H$, by

```math
 \prod_{p\mid x_{12},\,p\mid x'_{12}} p
 \ \prod_{\substack{p\mid X,\,p\mid X'\\p\le H^A}} p .
 \tag{8}
```

We explain the estimates for (8) directly in the independent prime model, without the free-factor decomposition. Condition on the first assignment, which includes $D$. For $0\le j\le j_0$ impose no change above $L_j$, besides agreement of $\delta$ above $L_{j_0}$. At each prime of $D$ above $L_{j_0}$ the latter event costs $s_\delta$. Those above $L_j$ must also match the whole label, at an additional factor $r_M/s_\delta$ each. Each prime of $x_{12}$ above $L_j$ must recur, at cost $b/p$ canceled in part by the factor $p$ in (8). We may ignore the requirement that no further edge primes be added there. By (5) and (5a) of the construction the product of these costs is at most

```math
 e^{2C_0} 2^{-h j_0-h j}.
 \tag{9}
```

In particular the test (5a) uses the actual first edge primes, with loss $\log(1/b)$ per prime. We can drop both prefix tests once their bounds have been extracted.

At other primes of $x_{12}$, averaging (8) over the second assignment costs at most $1+b$ per prime. For primes of $X$ up to $H^A$ the analogous bound is $`1+r_*`$. Averaging these upper factors over the original first assignment costs at most

```math
 \prod_{P\lt p\le T}\left(1+\frac{b^2}{p+1}\right)
 \prod_{P\lt p\le H^A}\left(1+\frac{r_*^2}{p+1}\right)
 \ll H^{b^2}(\log H)^{O(1)} .
 \tag{10}
```

Indeed at a given prime the first assignment to a specific mark has probability its weight divided by $p+1$. Using all primes in these products is an upper bound. No restriction on the first assignment is needed in (10) after using (9).

If there is a change above $L_{j_0}$, let $q$ be the largest, lying in $`(L_{j+1},L_j]`$ with $j<j_0$. Fix the two labels there and the outcomes at all other primes. In $\lambda_3/\lambda_1$ the exponent of $q$ is nonzero. For an edge change this is immediate. For a change on $D$ its value $\delta$ agrees, so equality also of the differences between coordinates 3 and 1 would identify its full label by (1). By (2) there are only boundedly many dyadic intervals for $q$.

The probability weight of the two labels at such a prime, relative to absence in both assignments, is $O(1/q)$. For a prime of $D$ this follows from $\rho$, and for a change on the edge it follows from conditional probability $b/q$ when outside $D$. Neither factor in (8) contains this prime since $q>L_{j_0}>H^A$ eventually. Sum over it first, obtaining $O(2^j/H)$ by the prime reciprocal bound on its dyadic intervals. In the remaining sum (9) is valid up to a constant factor. The removed prime was outside the second prefix above $L_j$ and removing its term in the first prefix costs at most $`\max_i1/s_i`$. Formally compare to the product law with that prime absent, keeping the resulting relaxed prefix on the remaining labels and dropping the absence condition after the prime sum. This justifies (9)–(10) also with the held prime.

Summing over $j<j_0$ for this case, or using (9) at $j=j_0$ if no such change exists, bounds the contribution to (5) by

```math
 \ll (\log H)^{O(1)}H^{b^2}
 \left(
   \frac{2^{-h j_0}}H \sum_{j\lt j_0} 2^{(1-h)j}
    +2^{-2h j_0}
 \right)=o(H^{-2}).
```

Indeed $0.99 h=1.0593>1+b^2=1.0484$. The second prefix is needed here because the shared edge can no longer be used to supply a prime with freely varying logarithm. This completes the proof of the projection estimate in all rooted graphs.
