# A superpolynomial scalar alphabet at a near-linear period

Let $`H(X)=X^{d/2}Q(X+X^{-1})`$ be a monic irreducible reciprocal integer polynomial with $`m=\log M(H)>0`$, and put $`D=\log(2d)`$. There are absolute positive constants $`c,C`$ and integers $`a,b,n`$, with $`b>1`$ odd and $`n`$ a squarefree semiprime, satisfying
```math
 \begin{aligned}
 n&\le C d(D^2+1/m), & b&\mid\gcd(Q(a),\Psi_n(a)),
 \\ \log b&\ge c\,\frac{nm}{\sqrt{dD}},
 &\log b&\ge c\sqrt{\frac dD}\,(1+mD^2).
 \end{aligned}
```
Here $`\Psi_n`$ is the minimal polynomial of $`\zeta_n+\zeta_n^{-1}`$. Every prime divisor of $`b`$ is $`\pm1\bmod n`$ and gives a degree-one place of the trace field. The recurrence $`w_{i+2}=aw_{i+1}-w_i\bmod b`$ gives $`b-1`$ nonzero symmetric words and $`b-1`$ nonzero antisymmetric words of exact period $`n`$. Indeed any nonzero multiple of a generating word has a prime-power component on which its multiplier has valuation below the modulus exponent. Dividing a putative shorter-period equality by that power and reducing modulo the prime would give a shorter period for the generating word over the residue field. Thus one alphabet grows faster than every power of the degree even along a hypothetical sequence with $`m\to0`$. The growth per site still depends on $`m`$ and $`d`$. [Near-linear detection and recurrence](a-near-linear-period-bound-for-primitive-scalar-colorings.md).

## Two different prime ranges

For a hypothetical sequence of measures tending to one, the full periodic-point count at these lengths has vanishing logarithmic growth per site. A fixed positive rate on a positive fraction of much shorter prime periods would suffice for a uniform gap. [Individual period cutoff and collective certificate](how-short-a-cycle-must-be-to-exceed-the-mahler-rate.md).

Choose large absolute constants $`A`$ and $`B`$, in that order, and put
```math
         Y=A\sqrt{dD},\qquad Z=Bd(D^2+1/m)/Y .
```
For large $`d`$, $`Z>2Y`$ and $`\log Y\asymp\log Z\asymp D`$ by Dobrowolski's degree bound. Take the primes $`p\in[Y,2Y)`$ and $`\ell\in[Z,2Z)`$ congruent to minus one modulo four times the product of the odd primes up to $`10000`$. Their counts are $`K\asymp Y/\log Y`$ and $`T\asymp Z/\log Z`$. For each prime $`10000<r\le\sqrt Y`$, Brun–Titchmarsh bounds the numbers congruent to one modulo $`r`$ in the two ranges by $`12K/(r-1)`$ and $`12T/(r-1)`$. Prime divisors $`r>\sqrt Y`$ account for at most $`4YZ\sum_{j>\sqrt Y}j^{-2}=o(KT)`$ pairs sharing such a divisor of $`p-1,\ell-1`$. Hence more than half the pairs have $`\gcd(p-1,\ell-1)=2`$. The two ranges are disjoint, so each pair gives a distinct order. [Prime interval construction](a-near-linear-period-bound-for-primitive-scalar-colorings.md#semiprimes-with-coprime-odd-parts).

Write $`\alpha_i`$ for the roots of $`H`$. Remove the prime exponents $`L`$ at which two distinct roots have equal $`L`$th powers. There are at most $`\log_2d`$ such primes and the removal costs $`o(KT)`$ pairs. The remaining rotation resultants are positive integers with
```math
 R_L=\left|\prod_{i,j}\prod_{1\ne\xi^L=1}(\alpha_j-\xi\alpha_i)\right|
     \le (Ld)^d \exp(2(d-1)Lm).
```
For $`n=p\ell`$ write $`S_n=|\mathop{\mathrm{Res}}(H,\Phi_n)|`$. Remove additionally the at most $`d`$ orders where a conjugate folded into the unit disk lies within $`(4YZ)^{-2}`$ of a primitive $`n`$th root. For every set $`\mathcal E`$ of at least a fixed positive fraction of $`KT`$ remaining compatible orders the near-linear proof gives
```math
 \sum_{n\in\mathcal E}\log S_n
       \ge \sum_{n\in\mathcal E}(\varphi(n)-1)m-O(d\,|\mathcal E|).
```
Indeed all $`n`$ are in $`[YZ,4YZ]`$, so fraction spacing and the two geometric sums give $`|\Phi_n(w)|\ge (4n^5)^{-1}`$ at any unmarked folded root $`w`$. In $`\Phi_{p\ell}(w)=\Phi_\ell(w^p)/\Phi_\ell(w)`$ truncate the negative logarithm of the numerator at $`12\log(2Z)`$, permissible since $`n<4Z^2`$. The total truncated loss over the long primes is $`O(T)`$ for each $`p,w`$, by the uniform prime moment estimate, and $`\sum_w\log|1-w|=\log|H(1)|-m\ge-m`$. [Rotation resultants](scalar-colorings-at-prime-times-dyadic-lengths.md#bounding-the-norm-from-nonscalar-and-ramified-primes). [Truncation and the integral norm](a-near-linear-period-bound-for-primitive-scalar-colorings.md#the-full-norms-outside-at-most-one-period-per-conjugate).

## Charging collisions among scalar roots

Fix a rational prime $`q`$ and a valuation $`v(q)=1`$ on a common splitting field over $`\mathbb Q_q`$. First discard all $`q`$-parts of $`S_n`$ at which $`q\mid n`$ or $`q\not\equiv\pm1\bmod n`$. Over every period together this costs at most $`\sum_p\log R_p+\sum_\ell\log R_\ell`$ in logarithms, by local decomposition groups and the Chinese remainder theorem. Next discard terms with $`\theta_i=\alpha_i+\alpha_i^{-1}\notin\mathbb Q_q`$. Their cost is at most $`2\log|\mathop{\mathrm{disc}}Q|`$ across all primes and all periods. [Pooled local bounds](a-near-linear-period-bound-for-primitive-scalar-colorings.md#degree-one-primes-of-the-trace-field).

The remaining positive valuations are $`v(\alpha_i-\zeta_i)`$, with $`\zeta_i`$ a primitive $`n`$th root. An index $`i`$ determines at most one $`\zeta_i`$ across all these periods, since roots of unity of order prime to $`q`$ have distinct reductions. Put $`t_i=\zeta_i+\zeta_i^{-1}\in\mathbb Q_q`$. The factor $`1-(\alpha_i\zeta_i)^{-1}`$ in $`\theta_i-t_i=(\alpha_i-\zeta_i)(1-(\alpha_i\zeta_i)^{-1})`$ is a unit because $`\zeta_i^2`$ does not reduce to one. The valuation equals the integer $`v_q(\theta_i-t_i)`$.

At $`(n,q)`$ group the contributing indices by $`\zeta_i^\ell`$. There are at most $`p-1`$ groups. Keep one index $`j`$ of largest valuation in each group. For a discarded index $`i`$ with representative $`j`$, set $`\xi=\zeta_j/\zeta_i`$. Then $`\xi^\ell=1`$ and
```math
                    v(\alpha_j-\xi\alpha_i)\ge v(\alpha_i-\zeta_i).
```
For $`\xi\ne1`$ the left side occurs in $`v_q(R_\ell)`$. For $`\xi=1`$ it occurs in $`v_q(\mathop{\mathrm{disc}}H)`$. Each ordered factor charged this way has a different discarded index. For fixed $`q`$ an index cannot be charged at another period, by uniqueness of its nearby root of unity. Thus this removal costs at most $`\sum_\ell\log R_\ell+\log|\mathop{\mathrm{disc}}H|`$ over all periods.

Write $`k_{n,q}`$ for the largest retained valuation, or zero in the empty case, and set $`b_n=\prod_q q^{k_{n,q}}`$. The retained logarithm is at most $`(p-1)\log b_n`$. Consequently for every subset $`\mathcal E`$ of the unmarked compatible periods,
```math
 \sum_{n=p\ell\in\mathcal E}\bigl(\log S_n-(p-1)\log b_n\bigr)
 \le\sum_p\log R_p+2\sum_\ell\log R_\ell
       +\log|\mathop{\mathrm{disc}}H|+2\log|\mathop{\mathrm{disc}}Q|.
```
At each prime of $`b_n`$ a maximizing trace $`t_i`$ gives $`Q(t_i)\equiv0\bmod q^{k_{n,q}}`$. Combining these traces across primes gives the required integer $`a`$.

## The gain on one cycle

Divide the upper bound by $`KTYZm`$. Up to an absolute constant the two long-prime sums contribute at most
```math
                   \frac{d\log(2Zd)}{KYZm}+\frac{4d}{KY}.
```
The first term tends to zero since $`YZm\ge Bd`$ and $`\log(2Zd)/K\to0`$. The second is $`O(A^{-2})`$ since $`KY\gg A^2d`$. Short-prime sums satisfy the same estimates with the two ranges exchanged. The discriminant terms total at most $`2d\log d+4(d-1)m`$ by the Vandermonde bound and the reciprocal discriminant identity, so their normalized contribution tends to zero.

Fix $`\delta=1/100`$. Choose $`A`$ so that the normalized upper bound eventually lies below $`\delta/8`$. Then choose $`B`$ so the $`d`$ marked periods cost less than $`\delta KT`$ and the $`O(d)`$ mean loss on each set of size at least $`\delta KT`$ is less than $`YZm/8`$. Since $`\varphi(n)-1\ge3n/4`$ for large $`d`$, fewer than $`\delta KT`$ unmarked compatible periods can satisfy $`(p-1)\log b_n<nm/8`$. Otherwise their aggregate deficit would exceed the upper bound. This gives a fixed positive fraction of successful pairs, each with $`\log b_n\gg Zm`$. For the finitely many degrees below the resulting threshold, the preceding near-linear theorem already gives $`n\asymp d(D^2+1/m)`$ and $`\log b\ge nm/(8d)`$. The factor $`\sqrt{d/D}`$ is bounded on this finite degree range. Decreasing $`c`$ gives both inequalities there as well.

## The local multiplicity can attain the projection bound

For odd primes $`p<\ell`$ take a prime $`q\equiv1\bmod p\ell`$. There are positive-measure irreducible reciprocal inputs of degree $`p-1`$ for which $`q\nmid R_pR_\ell`$, the full primitive norm at $`p\ell`$ has $`q`$-adic valuation $`p-1`$, and the largest scalar precision at $`q`$ is one. The example imposes no small-measure condition.

Choose a primitive $`p\ell`$th root $`z\in\mathbb Z_q`$ and use the powers $`z^{\pm j}`$ for $`1\le j\le(p-1)/2`$. All have order $`p\ell`$. The two prime-component projections of their reductions are each injective. Put $`t_j=z^j+z^{-j}`$. Prescribe a monic trace polynomial congruent to $`\prod_j(T-t_j-q)\bmod q^2`$. The simple residue roots lift to distance of valuation one from their prescribed primitive traces. Every other primitive trace has a different reduction.

Independently require the reciprocal lift to be irreducible modulo two. In degree $`2e=p-1`$ use an element of order $`2^e+1`$ over $`\mathbb F_2`$. Its orbit has size $`2e`$ since the order of two modulo $`2^e+1`$ divides $`2e`$ and cannot be a proper divisor, which would be at most $`e`$. Its $`2^e`$th power is its inverse. Its minimal polynomial is therefore reciprocal and has a monic trace description in characteristic two. Combine the two prescriptions on trace coefficients over $`\mathbb Z`$. The resulting reciprocal lift is irreducible. It is noncyclotomic: a cyclotomic factor containing a primitive $`p\ell`$th root modulo $`q`$ would have index $`p\ell q^j`$ and degree at least $`\varphi(p\ell)>p-1`$. Injectivity in the two coordinates excludes all nontrivial $`p`$- and $`\ell`$-rotations between roots modulo $`q`$. This proves the asserted local properties. [Exact projection and residue checks](verify_semiprime_scalar_budgets.gp).
