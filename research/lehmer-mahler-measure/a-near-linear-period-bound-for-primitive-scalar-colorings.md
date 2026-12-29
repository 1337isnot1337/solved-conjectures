# A near-linear period bound for primitive scalar colorings

Let $`H(X)=X^e Q(X+X^{-1})`$ be a monic irreducible reciprocal integer polynomial of degree $`d=2e`$ and logarithmic Mahler measure $`m>0`$. There is a squarefree semiprime $`n`$, an odd modulus $`b>1`$, and an integer $`a`$ with
```math
 n\ll d\log^2(2d)+\frac{d}{m},\qquad
 \log b\ge\frac{nm}{8d},\qquad b\mid \gcd(Q(a),\Psi_n(a)).
```
Here $`\Psi_n`$ is the minimal polynomial of $`\zeta_n+\zeta_n^{-1}`$. Every prime divisor of $`b`$ is congruent to $`1`$ or $`-1`$ modulo $`n`$. Each of these primes admits a local degree-one embedding of the trace field that realizes a primitive trace of this period modulo the prime. The recurrence $`w_{i+2}=aw_{i+1}-w_i\bmod b`$ gives both a symmetric and an antisymmetric word of exact period $`n`$ killed by $`H`$, from initial pairs $`(2,a)`$ and $`(0,1)`$, respectively. The constants are absolute. Dobrowolski's lower bound yields $`n\ll d\log^2(2d)+d\log^3(2d)/(\log\log(3d))^3`$. The factor $`m/d`$ remains in the lower bound for $`\log b/n`$. [Recurrence and exact period](scalar-colorings-at-prime-times-dyadic-lengths.md#recovering-the-modulus-and-the-primitive-word). [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401).

## Semiprimes with coprime odd parts

For all sufficiently large $`X`$ there is a set of $`K\asymp X/\log X`$ primes in $`[X,2X)`$, all congruent to three modulo four, with at least $`K^2/4`$ unordered pairs of distinct primes $`p,\ell`$ such that $`\gcd(p-1,\ell-1)=2`$.

Fix $`Z=10000`$ and let $`A`$ be four times the product of the odd primes up to $`Z`$. Take all primes in the interval congruent to $`-1\bmod A`$. The prime number theorem for this fixed arithmetic progression gives $`K\sim X/(\varphi(A)\log X)`$. No odd prime up to $`Z`$ divides $`p-1`$. For $`Z<r\le\sqrt X`$ prime, the primes of the set that are $`1\bmod r`$ occupy one reduced class modulo $`Ar`$. The Brun–Titchmarsh inequality bounds their number by $`12K/(r-1)`$ for large $`X`$. The ordered pairs sharing such a divisor account for at most $`144K^2\sum_{j>Z}(j-1)^{-2}<K^2/16`$. For $`\sqrt X<r<2X`$, there are at most $`2X/r`$ integers in the interval congruent to one modulo $`r`$, by counting positive multiples of $`r`$ up to $`2X`$. The sum of their squared counts is $`O(X^{3/2})=o(K^2)`$. Removing the diagonal and dividing by two gives the stated bound. [Montgomery–Vaughan form of Brun–Titchmarsh](https://dms.umontreal.ca/~andrew/PDF/Book.To2.5.pdf#page=45).

Let $`\alpha_1,\ldots,\alpha_d`$ be the conjugate roots of $`H`$. Remove any prime $`L`$ for which two distinct roots have the same $`L`$th power. There are at most $`\log_2 d`$ such primes. For each one some quotient of conjugates has order exactly $`L`$. Raising to the product of previous primes preserves that order, so the next powering reduces the field degree by a factor at least two. In the range $`X\gg\sqrt d\log(2d)`$, this deletion costs $`o(K^2)`$ pairs as $`d`$ increases. Retain the resulting set $`\mathcal N`$ of compatible semiprimes $`n=p\ell`$, so $`\#\mathcal N\ge K^2/5`$ for large $`d`$.

## One rotation resultant over many distinct periods

For each surviving prime $`L`$ put $`G_L(X)=\prod_{1\ne\xi^L=1}H(\xi X)\in\mathbb Z[X]`$ and $`R_L=|\mathop{\mathrm{Res}}(H,G_L)|`$. It is a positive integer. The product over ordered pairs of roots and the Vandermonde determinant give
```math
 R_L=L^d\left|\frac{\mathop{\mathrm{disc}}(H^{[L]})}{\mathop{\mathrm{disc}}(H)}\right|
 \le (Ld)^d \exp(2(d-1)Lm),
```
where $`H^{[L]}`$ has the powered roots with their multiplicities. For $`n\in\mathcal N`$ write $`S_n=|\mathop{\mathrm{Res}}(H,\Phi_n)|`$. Its bad part consists of the rational prime powers with residue characteristic $`q\mid n`$ or $`q\not\equiv\pm1\bmod n`$. The following bound charges all periods together:
```math
                   \prod_{n\in\mathcal N}(S_n)_{\mathrm{bad}}
                             \ \mid\ \prod_L R_L .
```
[Rotation resultant identity and fixed-period quotient](scalar-colorings-at-prime-times-dyadic-lengths.md#bounding-the-norm-from-nonscalar-and-ramified-primes).

For each bad $`(n,q)`$ choose $`L=p`$ or $`L=\ell`$ as follows. The cyclotomic decomposition group at $`q`$ contains an element sending a primitive $`z`$ to $`\xi z^{\pm1}`$ for some nonidentity $`L`$th root of unity $`\xi`$. For $`q\mid n`$ take inertia acting as minus one on the $`q`$-component and trivially on the other. For an unramified bad prime take an element of prime order $`r`$ in the image of the decomposition group modulo global signs. For $`r=2`$ any lift squares to one, since minus one is a nonsquare modulo $`p`$. Its two component signs differ. For odd $`r`$, the cyclic decomposition group contains an element of order $`r`$ mapping nontrivially to that image. Because $`\gcd(p-1,\ell-1)=2`$ it acts trivially on one component. In every case the required twist acts on just one of the two components after a possible global inversion.

For the chosen $`L`$ and each prime ideal above $`q`$ in $`\mathbb Z[z]`$, its valuation at $`G_L(z)`$ is at least that at $`H(z)`$. Indeed the decomposition group preserves valuations, and reciprocity replaces an inverted argument by its inverse times a unit in the value of $`H`$. Thus $`G_L`$ vanishes in the finite quotient $`B_{n,q}=\mathbb Z_q[X]/(\Phi_n,H)`$. Its order is $`q^{v_q(S_n)}`$.

Fix $`q`$ and $`L`$, and take every $`n`$ assigned to them. Their polynomials $`\Phi_n`$ are pairwise comaximal over $`\mathbb Z_q`$. In characteristic $`q`$ the roots of $`\Phi_n`$ have exact order $`n/q^{v_q(n)}`$. For squarefree semiprimes that order identifies $`n`$: when divisible by $`q`$ it leaves one prime; otherwise it leaves the whole semiprime. Distinct reductions have resultant a $`q`$-adic unit. The Chinese remainder theorem gives a surjection from $`\mathbb Z_q[X]/(H,G_L)`$ onto the product of these $`B_{n,q}`$. The domain has order $`q^{v_q(R_L)}`$. Multiplying over $`q`$ and $`L`$ proves the simultaneous divisibility claim.

## The full norms outside at most one period per conjugate

Set $`B=4X^2`$ so that $`B/4\le n\le B`$. Fold each exterior conjugate into the closed unit disk by inversion, leaving the others in place. For each folded point $`w`$ discard every $`n`$ with $`|w-\zeta|<B^{-2}`$ for some primitive $`n`$th root $`\zeta`$. Distinct roots of unity of orders at most $`B`$ are at distance at least $`4/B^2`$, by spacing of reduced fractions. Hence at most $`d`$ periods are discarded altogether.

At every remaining period $`|\Phi_n(w)|\ge(4n^5)^{-1}`$. If $`|1-w^n|\ge n^{-2}`$, then $`|1-w|\ge |1-w^n|/n`$. The identity
```math
      \Phi_{p\ell}(w)=\frac{(1-w^{p\ell})(1-w)}
                              {(1-w^p)(1-w^\ell)}
```
gives the bound. The folded points have infinite multiplicative order. If $`|1-w^n|<n^{-2}`$, the principal logarithm of $`w^n`$ has absolute value at most $`2n^{-2}`$, giving an $`n`$th root of unity $`\zeta`$ with $`|w-\zeta|\le3n^{-3}<B^{-2}`$ for large $`X`$. It has order dividing $`p`$ or $`\ell`$. If $`\zeta^p=1`$, each of the $`\ell`$ terms $`w^{pj}`$, $`0\le j<\ell`$, differs from one by at most $`n|w-\zeta|<3n^{-2}`$. Their sum has modulus at least $`\ell/2`$. Divide by $`1+w+\cdots+w^{\ell-1}`$, of modulus at most $`\ell`$, to obtain $`|\Phi_n(w)|\ge1/2`$. The case $`\zeta^\ell=1`$ exchanges the primes.

For every surviving pair and every folded root, set $`b_\ell(v)=\max(0,-\log|\Phi_\ell(v)|)`$. Since $`\Phi_{p\ell}(w)=\Phi_\ell(w^p)/\Phi_\ell(w)`$ and $`|\Phi_\ell(w)|\le2/|1-w|`$,
```math
 \log|\Phi_{p\ell}(w)|
   \ge \log|1-w|-\log 2-\min\{b_\ell(w^p),12\log(2X)\}.
```
When the truncation applies, the right side is at most $`-12\log(2X)`$, and the preceding lower bound $`|\Phi_n(w)|\ge(4n^5)^{-1}`$ proves the inequality. The integral norm clears the first term over the folded roots: $`\sum_w\log|1-w|=\log|H(1)|-m\ge-m`$.

For every fixed $`p`$ and $`w`$, the sum of the truncated losses over all primes $`\ell\in[X,2X)`$ is $`O(X/\log X)`$ by the uniform prime exponential-moment bound. Every loss is nonnegative, so summing over $`p`$ and restricting to any subset of the selected pairs gives total loss $`O(K^2)`$ per folded root. Here $`K\asymp X/\log X`$ with an absolute constant for our fixed progression. Reciprocity of $`\Phi_n`$ adds $`\varphi(n)m`$ to the folded logarithmic sum at each length. Therefore, whenever $`\mathcal E`$ is a subset of the unmarked semiprimes with $`\#\mathcal E\ge K^2/20`$,
```math
 \sum_{n\in\mathcal E}\log S_n
 \ \ge\ \sum_{n\in\mathcal E}\bigl(\varphi(n)m-m\bigr)-O(d\,\#\mathcal E).
```
[Uniform truncated prime moment, including points arbitrarily close to roots of unity](averaging-reflected-counts-over-prime-cycle-lengths.md#a-uniform-estimate-on-a-dyadic-interval-of-primes).

Choose $`X=C\sqrt{d\log^2(2d)+d/m}`$. The degree-dependent lower bound of Dobrowolski gives $`\log X\asymp\log(2d)`$ for large $`d`$. An absolute choice of $`C`$ yields $`d\le K^2/10`$, so the unmarked semiprimes number at least $`K^2/10`$. By increasing $`C`$ we can make $`O(d)`$ in the last inequality at most $`X^2m/8`$, since $`X^2m\ge C^2d`$. For large $`X`$, $`\varphi(n)-1\ge3n/4`$. The total logarithm of all the bad parts is bounded by
```math
         K\bigl(d\log(2Xd)+4dXm\bigr).
```
This is $`o(K^2 X^2m)`$ as $`d`$ grows. In the first term use $`X^2m\ge C^2d`$ and $`\log(2Xd)/K=o(1)`$. In the second use $`d/(KX)\ll d\log X/X^2\ll 1/\log(2d)`$. For the stronger local conclusion we add the following discriminant estimate to this budget.

## Degree-one primes of the trace field

Fix a good rational prime $`q`$ and view all roots $`\theta_i`$ of $`Q`$ in a common splitting field over $`\mathbb Q_q`$. The primitive traces $`t=\zeta+\zeta^{-1}`$ of the lengths for which $`q`$ is good lie in $`\mathbb Z_q`$. They have distinct reductions across all lengths, counting each inverse pair once: a trace determines its two roots in the residue field closure, hence their order. Write $`v(q)=1`$. If $`\theta_i`$ does not belong to $`\mathbb Q_q`$ and $`v(\theta_i-t)>0`$, take a distinct local conjugate $`\theta_j`$. Then $`v(\theta_j-t)=v(\theta_i-t)`$ and $`v(\theta_i-\theta_j)\ge v(\theta_i-t)`$. For each $`i`$, at most one $`t`$ has positive valuation. Summing these charges over $`i`$ uses distinct ordered pairs in the discriminant. Thus the sum of all the valuations from roots outside $`\mathbb Q_q`$, across every good length, is at most $`v_q(\mathop{\mathrm{disc}} Q)`$.

The full norm counts each trace twice, so these contributions cost at most $`2\log|\mathop{\mathrm{disc}}Q|`$ globally. Factoring $`H`$ into $`X^2-\theta_i X+1`$ gives
```math
 |\mathop{\mathrm{disc}}H|=|Q(2)Q(-2)|\,|\mathop{\mathrm{disc}}Q|^2,
 \qquad
 2\log|\mathop{\mathrm{disc}}Q|\le d\log d+2(d-1)m .
```
Indeed the resultant between two quadratics is $`(\theta_i-\theta_j)^2`$, the two endpoint values are nonzero integers, and the last inequality is the Vandermonde bound for $`H`$. This additional cost is $`o(K^2 X^2m)`$ by the choice of $`X`$.

Let $`S_n^{(1)}`$ retain only the contributions from good $`q`$ and roots $`\theta_i\in\mathbb Q_q`$. If at least $`K^2/20`$ of the unmarked lengths had $`\log S_n^{(1)}<nm/8`$, applying the full-norm sum bound to those lengths would exceed both budgets combined. At least $`K^2/20`$ lengths therefore satisfy the lower bound for large $`d`$. Increasing $`C`$ treats bounded degrees as well: their positive measures have a fixed lower bound, and both budget ratios and the excluded fraction of periods tend to zero uniformly as $`C`$ increases.

For any such $`n`$, let $`k_q`$ be the maximum of $`v_q(\theta_i-t)`$ over genuine $`\mathbb Q_q`$ roots and primitive traces at good $`q`$, with zero for an empty set. Only $`e`$ pairs can contribute at any $`q`$, and these local valuations are integers. The full norm doubles their multiplicities. Consequently $`b=\prod_q q^{k_q}`$ satisfies $`d\log b\ge\log S_n^{(1)}`$. At each prime dividing $`b`$ use a maximizing trace $`t`$ modulo $`q^{k_q}`$. It agrees with a root of $`Q`$ modulo the same power, so combining the traces by the Chinese remainder theorem gives the required integer $`a`$. The embedding into $`\mathbb Q_q`$ gives a prime of local degree one in the trace field. The reciprocal root field at this place splits if $`q\equiv1\bmod n`$ and is unramified quadratic if $`q\equiv-1\bmod n`$. This follows by lifting the two distinct roots of $`Z^2-\theta_iZ+1`$ from the residue field or its quadratic extension.

The discriminant charge can be attained even when the local trace field is unramified. For $`Q(Y)=(Y-33)^2-2\cdot43^2`$, the trace field is $`\mathbb Q(\sqrt2)`$ and $`43`$ is inert. The associated irreducible reciprocal quartic has a primitive period-$`21`$ scalar trace modulo $`43`$. Its full norm at that period has $`43`$-adic valuation four, twice the discriminant valuation of $`Q`$. [Exact checks of the shared budgets and index example](verify_semiprime_scalar_budgets.gp).
