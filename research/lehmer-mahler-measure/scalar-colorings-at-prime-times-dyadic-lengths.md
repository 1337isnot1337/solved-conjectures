# Scalar colorings at prime times dyadic lengths

Every monic irreducible reciprocal integer polynomial of degree $`d`$ and positive logarithmic Mahler measure admits a nonzero scalar coloring of exact period $`O_\varepsilon(d^{7/4+\varepsilon})`$ for every $`\varepsilon>0`$. The first bound below gives a positive fraction of admissible prime lengths after excluding an antipodal pair. The final argument chooses an auxiliary prime separately for each polynomial. [All reciprocal inputs](#the-same-exponent-for-every-original-reciprocal-input).

Let $`H`$ be a monic, irreducible, reciprocal integer polynomial of degree $`d=2e`$, with positive logarithmic Mahler measure $`m`$. Assume $`H(-X)\ne H(X)`$. Choose the power of two $`u`$ in $`[32d,64d)`$. There is an absolute effective constant $`C`$ such that, for every real $`X\ge Cd\log(2d)`$, at least a third of the primes $`\ell\in[X,2X)`$ give a length $`n=2u\ell`$ and an integer trace $`a`$ with
```math
 \gcd\bigl(Q(a),\Psi_n(a)\bigr)\ \ge\ b,\qquad
 \log b\ge\frac{nm}{16d},\qquad
 \gcd(b,n)=1 .
```
Here $`H(Z)=Z^e Q(Z+Z^{-1})`$ and $`\Psi_n`$ is the minimal polynomial of $`\zeta_n+\zeta_n^{-1}`$. The modulus $`b`$ can be chosen with every prime divisor congruent to $`1`$ or $`-1`$ modulo $`n`$. In particular, one cycle of length $`O(d^2\log(2d))`$ has a nonzero scalar coloring of exact period $`n`$. This is a finite detection bound for each input. Its logarithmic rate still contains the factor $`m/d`$. [Prime-length averaging and the local detection theorem](averaging-reflected-counts-over-prime-cycle-lengths.md#how-many-primes-lose-half-the-expected-logarithm). [Scalar trace recurrence](one-modular-trace-captures-the-reflected-coloring-rate.md#recovering-a-single-integer-trace).

## The full norm on a positive fraction of prime lengths

For each conjugate $`\alpha_i`$ of a root of $`H`$, form $`-\alpha_i^u`$. The polynomial with this multiset of roots is $`J^s`$ for a monic irreducible $`J`$ and an integer $`s\ge1`$, since every conjugate of $`-\alpha_1^u`$ occurs equally often. We have $`s\deg J=d`$ and $`s\log M(J)=um`$. The identity $`\Phi_{2u\ell}(Z)=\Phi_\ell(-Z^u)`$ for odd primes $`\ell`$ gives
```math
 S=\left|N_{\mathbb Q(\zeta_n)/\mathbb Q} H(\zeta_n)\right|
    =\left|\mathop{\mathrm{Res}}(J,\Phi_\ell)\right|^s .
```
The local detection theorem applied to $`J`$ gives $`\log S\ge(\ell-1)um/2`$ on at least half the primes of the interval once $`X`$ exceeds a constant times $`\max\{d\log(2d),d/(um)\}`$. We can take $`X\ge Cd\log(2d)`$. Indeed Dobrowolski's effective lower bound gives $`1/m\ll(\log(2d)/\log\log(3d))^3`$. Increasing $`C`$ also ensures $`\ell m\ge\log(2\ell d)`$ throughout the interval. [Dobrowolski’s theorem](https://doi.org/10.4064/aa-34-4-391-401).

For $`L=2\ell`$, discard primes for which two distinct conjugates of $`\alpha_1`$ have equal $`L`$th powers. There are at most $`\log_2 d`$ such primes. No pair differs by a sign, by irreducibility and the assumption on $`H(-Z)`$. Each discarded prime therefore supplies two conjugates of $`\alpha_1^2`$ with ratio of exact order $`\ell`$. If $`A`$ is the product of previously discarded primes, that ratio still has order $`\ell`$ after raising to $`A`$. Consequently the extension from $`\mathbb Q(\alpha_1^{2A\ell})`$ to $`\mathbb Q(\alpha_1^{2A})`$ has degree at least two. The product of these successive degrees is at most $`d`$. For an absolute choice of $`C`$, the dyadic interval contains at least $`6\log_2 d`$ primes, leaving at least a third that meet both tests.

## Bounding the norm from nonscalar and ramified primes

Fix a surviving length and put $`z=\zeta_n`$. The polynomial
```math
 G_L(Z)=\prod_{\substack{\xi^L=1\\\xi\ne1}}H(\xi Z)
```
has integral coefficients by Galois invariance. Its resultant with $`H`$ is nonzero by the second test. Write $`H^{[L]}`$ for the monic polynomial with roots $`\alpha_i^L`$. Multiplication over all ordered pairs of roots gives
```math
 R_L=|\mathop{\mathrm{Res}}(H,G_L)|
     =L^d\left|\frac{\mathop{\mathrm{disc}}(H^{[L]})}{\mathop{\mathrm{disc}}(H)}\right|
     \le (Ld)^d \exp\bigl(2(d-1)Lm\bigr).
```
Off the diagonal the factors in the product combine to $`|(\alpha_i^L-\alpha_j^L)/(\alpha_i-\alpha_j)|`$. The diagonal contributes $`L^d`$ because $`|\prod_i\alpha_i|=1`$. For the inequality use the ordinary Vandermonde determinant: each row at $`\alpha_i^L`$ has norm at most $`\sqrt d\max(1,|\alpha_i^L|)^{d-1}`$, and the original discriminant is a nonzero integer.

Call a rational prime bad if it divides $`n`$ or its residue class is outside $`\{1,-1\}`$ modulo $`n`$. For every prime ideal $`\mathfrak P`$ of $`\mathbb Z[z]`$ over a bad prime, its decomposition group contains an automorphism $`z\mapsto z^\tau`$ with
```math
                  z^\tau=\xi z^{\varepsilon},
       \qquad \varepsilon\in\{1,-1\},\quad \xi^L=1,\quad \xi\ne1 .
```
For an unramified bad prime the image of its decomposition group in $`(\mathbb Z/n)^\times/\{1,-1\}`$ is nontrivial. Lift an element of prime order $`r`$ in this image to the decomposition group. For odd $`r`$, its component modulo $`2u`$ is a sign, since the group at $`2u`$ modulo signs is a 2-group. For $`r=2`$ its square is $`1`$ modulo $`n`$, since $`-1`$ is not a square modulo four. A solution of $`\tau^2=1\bmod 2u`$ is a sign modulo $`u`$, by the valuations of the two consecutive even numbers $`\tau-1,\tau+1`$. Thus $`\tau\equiv\varepsilon\bmod u`$ in either case. Its nontrivial image ensures $`\tau\not\equiv\varepsilon\bmod n`$.

For primes over two take the inertia element equal to $`1+u`$ modulo $`2u`$ and $`1`$ modulo $`\ell`$. For primes over $`\ell`$ take the inertia element equal to $`1`$ modulo $`2u`$ and $`-1`$ modulo $`\ell`$. These independently acting inertia groups follow from total ramification of the primary cyclotomic extension and unramifiedness of the coprime-conductor component.

The chosen element fixes $`\mathfrak P`$, so $`H(z^\tau)`$ and $`H(z)`$ have equal valuations. Reciprocity changes $`H(\xi z^{-1})`$ to a unit times $`H(\xi^{-1}z)`$ when needed. Thus $`v_{\mathfrak P}(G_L(z))\ge v_{\mathfrak P}(H(z))`$. The product of the local quotients at all bad prime ideals dividing $`H(z)`$ is a quotient of $`\mathbb Z[Z]/(H,G_L)`$, by evaluation at $`z`$ and the Chinese remainder theorem. The latter group has order $`R_L`$ by the determinant of multiplication by $`G_L`$ on $`\mathbb Z[Z]/H`$. Hence the entire bad part of $`S`$ divides $`R_L`$. In particular
```math
 \log S_{\mathrm{bad}}\le d\log(2\ell d)+4(d-1)\ell m\le 5d\ell m .
```

## Recovering the modulus and the primitive word

Every remaining prime $`p`$ splits completely in the real cyclotomic field of conductor $`n`$. The roots $`t_j`$ of $`\Psi_n`$ lie in $`\mathbb Z_p`$ and have distinct reductions, since the characteristic is prime to $`n`$ and primitive inverse pairs have distinct traces. Define $`v_p^*=\max_j v_p(Q(t_j))`$. At most $`e`$ terms are positive. The norm from the full cyclotomic field has twice the real multiplicity, so $`v_p(S)=2\sum_j v_p(Q(t_j))\le d v_p^*`$. At a maximizing root $`t_j`$, choose its residue modulo $`p^{v_p^*}`$. The Chinese remainder theorem combines these choices into one scalar $`a`$ modulo $`b=\prod_p p^{v_p^*}`$, giving $`b\mid Q(a),\Psi_n(a)`$. Since $`\ell\ge3`$ and $`u\ge32d`$,
```math
  d\log b\ge\log S-\log S_{\mathrm{bad}}
       \ge \left(\frac{u}{3}-5d\right)\ell m
       \ge \frac{u\ell m}{8}.
```

Take the recurrence $`c_{j+2}=a c_{j+1}-c_j\bmod b`$ with initial values $`(0,1)`$. In the free quadratic algebra with $`Z^2-aZ+1=0`$, both $`\Phi_n(Z)`$ and $`H(Z)`$ vanish. This gives an antisymmetric zero-sum $`n`$-periodic word killed by $`H`$, since $`\Phi_n`$ divides $`(Z^n-1)/(Z-1)`$. Reduction at any prime of $`b`$ gives the sequence $`(w^j-w^{-j})/(w-w^{-1})`$ for a primitive $`n`$th root $`w`$ in the residue field or its quadratic extension. The two characters are distinct, so the word has exact period $`n`$. The symmetric initial pair $`(2,a)`$ gives the same exact period, and its multiples give $`b`$ distinct symmetric words because $`b`$ is odd. The antisymmetric word also has $`b`$ distinct multiples. [Exact norm, rotation and scalar checks](verify_dyadic_prime_scalar_detection.gp).

## Shorter periods after excluding all torsion ratios

Suppose no quotient of distinct conjugates of a root of $`H`$ is a root of unity. For every $`\varepsilon>0`$, some length $`n\ll_\varepsilon d^{7/4+\varepsilon}`$ has a scalar modulus with $`\log b\ge nm/(16d)`$.

For any power of two $`u\ge4`$ and odd prime $`\ell`$, keep $`n=2u\ell`$. A prime of even real residue degree has an involution in the image of its decomposition group modulo signs. Its lift has square one since $`-1`$ is not a square modulo four. This time the component modulo $`\ell`$ is a sign, giving a nontrivial twist of order dividing $`2u`$. Both ramified primes also have such a twist: at two use the factor $`-1`$, and at $`\ell`$ invert the $`\ell`$-component and reverse the sign globally. The same quotient argument bounds the product of all these parts of the norm by $`R_{2u}`$.

For an unramified prime $`p`$ of odd real residue degree $`f>1`$, the pair product gives
```math
                     (f-1)v_p(S)\le v_p(R_\ell).
```
Its decomposition group in the full cyclotomic field is cyclic of order $`f`$ or $`2f`$. Take its subgroup of order $`f`$, which fixes the $`2u`$-component, and choose a generator $`\tau`$. Extend the valuation normalized by $`v(p)=1`$ to a common splitting field of $`H`$ and $`\Phi_n`$, and lift $`\tau`$ to the decomposition group there by restriction of local Galois groups. Each term $`v(\alpha_i-z^a)>0`$ in $`v_p(S)`$ determines $`a\bmod n`$ from $`i`$ since primitive roots remain distinct in characteristic $`p`$. For each $`1\le j<f`$, put $`\xi_j=\tau^j(z^a)/z^a`$. These are distinct nontrivial $`\ell`$th roots. The conjugate $`\tau^j\alpha_i`$ is as close to $`\xi_jz^a`$ as $`\alpha_i`$ is to $`z^a`$. Hence $`v(\tau^j\alpha_i-\xi_j\alpha_i)\ge v(\alpha_i-z^a)`$. These terms occur separately in $`v(R_\ell)`$: the input index identifies $`a`$ and the twist identifies $`j`$. This proves the inequality even at primes ramified in the splitting field of $`H`$.

Fix $`0<\eta<1/4`$, take $`X=C_\eta d\log^2(2d)`$ and put $`z_0=X^{1/4-\eta}`$. There are $`\gg_\eta X/\log^2 X`$ primes $`\ell\in[X,2X)`$ congruent to three modulo four for which all prime divisors of $`(\ell-1)/2`$ exceed $`z_0`$. Sieve the odd numbers $`(\ell-1)/2`$ at odd primes. For an odd squarefree $`k`$, divisibility by $`k`$ selects one reduced residue class of $`\ell`$ modulo $`4k`$, with relative density $`1/\varphi(k)`$ among the prescribed primes modulo four. Bombieri–Vinogradov gives level $`X^{1/2-\eta}`$ on the interval by summing its usual errors over these moduli. The local densities $`1/(p-1)`$ give sieve dimension one. The lower linear sieve is positive since $`(1/2-\eta)/(1/4-\eta)>2`$, and its density product is comparable to $`1/\log z_0`$. [Lower linear sieve, Lemma 2.5](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/weighted-sieves-with-switching/986429394BA969687D48224E177E2F1C). [Rough factors of shifted primes, proof of Theorem 3](https://www.impan.pl/shop/en/publication/transaction/download/product/83870#page=14).

Choose $`u`$ dyadic between $`64d/z_0`$ and $`128d/z_0`$ for large $`d`$. The truncated exponential-moment argument in the prime averaging theorem removes at most $`d`$ exceptional primes and bounds the remaining number failing $`\log S\ge(\ell-1)um/2`$ by $`O((X/\log X)\exp(-cXum/d))`$. Choose $`C_\eta`$ large enough to make the first loss at most a quarter of the sifted set. The second is negligible by the degree bound on $`1/m`$. For a surviving prime in the sifted set, every odd real residue degree $`f>1`$ divides the odd part of $`\ell-1`$, so $`f>z_0`$. Consequently
```math
             \log S_{\mathrm{bad}}\le\log R_{2u}
                                     +\frac{\log R_\ell}{z_0-1}.
```
Divide by $`u\ell m`$. The bound for $`R_{2u}`$ contributes at most $`d\log(2ud)/(u\ell m)+4d/\ell=o(1)`$. The second term contributes at most $`d\log(\ell d)/((z_0-1)u\ell m)+2d/((z_0-1)u)\le1/32+o(1)`$, using Dobrowolski again. The good part of the full norm therefore retains at least $`u\ell m/8`$ in its logarithm, and the preceding scalar construction applies. Finally $`2u\ell\ll_\eta dX^{3/4+\eta}`$. Choosing $`\eta<\varepsilon`$ absorbs the logarithmic factor, and the first theorem covers the remaining bounded degrees. The sharper exponent uses the ordinary Bombieri–Vinogradov constants.

## The same exponent for every original reciprocal input

For every $`\varepsilon>0`$ and every monic irreducible reciprocal $`H`$ of positive measure, there is a scalar word for $`H`$ itself at some exact period $`n\ll_\varepsilon d^{7/4+\varepsilon}`$, with $`\log b\ge nm/(16d)`$. This covers even polynomials in $`Z`$ and allows distinct conjugates to differ by roots of unity.

Choose an odd prime $`p`$ such that no quotient of distinct conjugates has order a power of $`p`$. At most $`\log_2d`$ primes fail. For each failing prime take an observed order $`p^a`$, and raise successively to the corresponding prime powers. Every earlier exponent is coprime to the next prime, so the new collision drops the degree by at least two. One of the first $`2+\lfloor\log_2d\rfloor`$ odd primes works, giving $`p\ll\log(2d)\log\log(3d)`$. Every $`R_{p^k}`$ is nonzero.

Use $`X=C_\eta d p\log^2(2d)`$, $`z_0=X^{1/4-\eta}`$ and the same sifted primes $`\ell`$. For large $`d`$ one has $`p<z_0`$. Let $`u=p^{k-1}`$ be the least $`p`$-power at least $`64d/z_0`$, and put $`n=pu\ell`$. Then $`u<64pd/z_0`$ and $`u\ge p`$ for large $`d`$. The identity
```math
       \Phi_{pu\ell}(Z)=\prod_{\substack{\omega^p=1\\\omega\ne1}}
                                    \Phi_\ell(\omega Z^u)
```
follows by comparing primitive roots and leading coefficients. Prime averaging now uses the multiset of $`D=d(p-1)`$ nontorsion entries $`\omega\alpha_i^u`$, counting all powering multiplicities. Their total logarithmic measure is $`(p-1)um`$. The proof by folding, discarding one worst prime per entry and averaging the truncated losses applies directly. At most $`D+O((X/\log X)\exp(-cXum/d))`$ primes fail the lower bound $`\log S\ge(\ell-1)(p-1)um/2`$. Remove also the at most $`\log_2d`$ primes with $`R_\ell=0`$, by the degree-drop argument. Since $`\log X\asymp_\eta\log(2d)`$ for large $`d`$, a large $`C_\eta`$ leaves $`\gg_\eta X/\log^2X`$ sifted primes.

For each surviving length the local estimate uses two rotation resultants:
```math
          \log S_{\mathrm{bad}}\le \log R_{pu}
                                      +\frac{\log R_\ell}{z_0-1}.
```
For even real residue degree the involution has square one globally since $`\ell\equiv3\bmod4`$. Its component modulo the prime $`\ell`$ is a sign, giving a nontrivial rotation of order dividing $`pu`$. For odd real residue degree $`f>1`$ sharing a prime divisor $`r`$ with $`\varphi(pu)`$, one has $`r\le p<z_0`$, so $`r\nmid\ell-1`$. The subgroup of order $`r`$ in the full decomposition group has nontrivial image modulo global signs and fixes the $`\ell`$-component, again giving a rotation of order dividing $`pu`$. At the ramified prime $`p`$, take nontrivial inertia acting solely on the $`pu`$-component. At $`\ell`$, take inertia inverting its component and use reciprocal symmetry. All these local factors together divide $`R_{pu}`$.

For the remaining bad primes, $`f>1`$ is odd and coprime to $`\varphi(pu)`$. The subgroup of order $`f`$ in the full decomposition group fixes the $`pu`$-component. Its faithful action on the $`\ell`$-component gives $`f\mid\ell-1`$, so $`f>z_0`$. The root-pair counting proof applies with its $`f-1`$ distinct nontrivial $`\ell`$th roots of unity.

Dividing the bad-norm estimate by $`nm`$ bounds it by
```math
 \frac{d\log(pud)}{nm}+\frac{2d}{\ell}
 +\frac{d\log(\ell d)}{(z_0-1)nm}+\frac{2d}{(z_0-1)pu}
       \le\frac1{32}+o(1).
```
The first and third terms tend to zero by the degree bound on $`1/m`$, and $`uz_0\ge64d`$ controls the last. The full norm lower bound and $`p\ge3`$ give $`\log S_{\mathrm{good}}\ge nm/16`$ for large $`d`$, and the scalar quotient has $`d\log b`$ at least that large. The length is $`O_\eta(p^2d X^{3/4+\eta})`$, hence $`O_\varepsilon(d^{7/4+\varepsilon})`$ on choosing $`\eta<\varepsilon`$.

For the finitely many bounded degrees, choose $`u`$ as a $`p`$-power at least $`64d`$ and take a sufficiently large fixed sieve window for each degree. The degree-dependent lower bound on $`m`$, the finite bound on $`p`$ and the same estimates give $`z_0>p`$ and a uniform length bound within each such degree.
