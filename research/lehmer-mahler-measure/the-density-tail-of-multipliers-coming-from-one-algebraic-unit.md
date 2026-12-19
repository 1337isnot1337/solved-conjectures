# The density tail of multipliers coming from one algebraic unit

Fix a nontorsion algebraic unit $`\alpha`$ with minimal polynomial $`P`$ of degree $`d`$. At an odd prime $`p`$ put $`n=\lceil\log_2p\rceil`$. Let $`R_\alpha(p)`$ count distinct $`x\in\mathbb F_p^\times`$ for which $`P(x^k)=0\bmod p`$ for at least one $`1\le k\le n`$. All eligible roots and all these exponents are included; the count has no test on the multiplicative order, endpoint size or scattering trace. For a set of primes $`\mathcal E`$ write $`\mathbb P_X(\mathcal E)`$ for its proportion among the primes in $`(X,2X]`$. Then
```math
 \limsup_{X\to\infty}\mathbb P_X\{R_\alpha(p)>B\ln p\}
 \le \exp\!\left[-\left(\frac{2}{\ln2}-o_\alpha(1)\right)
                     \ln B\,\ln\ln B\right]\qquad(B\to\infty).          \tag{1}
```
The prime limit is taken at each fixed $`B`$. The constant is sharp even after retaining only the high-order marks in any one of the support intervals supplied by this source. More precisely let $`\sigma=\lim_j\ln|S_j(\alpha)|/(j\ln2)`$, and take $`I=(a,b)`$ with $`0<a<b<1`$, $`b>\sigma`$. Intersect the counted family with the marks of order greater than $`\sqrt p`$ whose original support has logarithm in $`I\ln p`$. For that restricted family the lower dyadic proportion is at least the right side of (1) with $`2/\ln2+o_{\alpha,I}(1)`$ in the exponent instead. The same statement holds for the signed annular moment interval $`(p^{-b},p^{-a})`$ when $`b`$ exceeds the native collision exponent. The previous lower proof constructs its marks from the very powers $`k\le n`$ used here. In particular the upper and lower dyadic tails agree to leading order for each such observable, for the same fixed $`\alpha`$. The upper count in (1) does not control marks outside this family. [Construction for one support interval](counting-multipliers-in-one-interval-of-binary-subset-sum-sizes.md#multiplying-the-number-of-field-elements-at-one-prime) · [Punctured annular moment interval](counting-multipliers-in-one-interval-of-binary-subset-sum-sizes.md#an-interval-for-the-punctured-scattering-trace)

## Small divisors of the residual index

For a root $`y`$ of $`P`$ in the field put $`i_p(y)=(p-1)/\mathop{\mathrm{ord}}_p(y)`$. Let $`N=\lceil\log_2(2X)\rceil`$, so that $`n\le N`$ on this dyad. Uniformly for $`1\le t\le N^{1/16}`$ and all sufficiently large $`X`$,
```math
 \mathbb P_X\{\text{some root }y\text{ has }t\mid i_p(y)\}
                   \ll_\alpha \frac1{t\varphi(t)} .                     \tag{2}
```
Put $`K=\mathbb Q(\alpha)`$ and $`L_t=K(\mu_t,\alpha^{1/t})`$. The rank-one Kummer degree bound gives $`[L_t:K(\mu_t)]\gg_\alpha t`$, and $`[K(\mu_t):K]\ge\varphi(t)/d`$. There is an elementary uniform discriminant bound for this application. The $`dt^2`$ algebraic integers $`\zeta_t^i(\alpha^{1/t})^j`$ with $`0\le i<t`$, $`0\le j<dt`$ span $`L_t`$ over the rationals, by the two monic annihilating polynomials. Their house is bounded in terms of $`\alpha`$ alone. Choose a basis subset. Its discriminant bounds the absolute field discriminant from above, so Hadamard gives $`\ln|\mathrm{disc}(L_t)|\ll_\alpha t^2\ln(2t)`$. [Perucca, Sgobba and Tronto, uniform Kummer degree bounds](https://orbilu.uni.lu/bitstream/10993/42470/1/PST-Kummer-degree.pdf#page=1)

Omit the finitely many primes dividing the discriminant of $`P`$. A root $`y`$ gives a degree-one prime of $`K`$. If $`t\mid i_p(y)`$, its residue field contains $`\mu_t`$ and all $`t`$ roots of $`T^t-y`$. Since $`p>t`$, the roots lift by Hensel and this prime splits completely in $`L_t/K`$. Thus $`L_t`$ has at least $`[L_t:K]`$ prime ideals of norm $`p`$. The unconditional effective prime ideal theorem gives $`\pi_{L_t}(2X)\ll X/\ln X`$ uniformly here. For instance, apply the Lagarias–Odlyzko estimate to the trivial extension of $`L_t`$; its possible exceptional-zero term is at most $`\mathrm{Li}(2X)`$. The required condition $`\ln(2X)\ge10[L_t:\mathbb Q](\ln|\mathrm{disc}(L_t)|)^2`$ and the negligibility of the exponential error follow from $`[L_t:\mathbb Q]\le dt^2`$ and the displayed discriminant bound. Dividing by the extension degree and the number of dyadic primes proves (2). [Unconditional effective Chebotarev, Theorem B](https://par.nsf.gov/servlets/purl/10152051#page=3)

## Separating the small and large prime factors

In the cyclic multiplicative group the equation $`x^k=y`$ has either zero roots or $`g=\gcd(k,p-1)`$ roots, in which case $`g\mid i_p(y)`$. Use $`g=\sum_{t\mid g}\varphi(t)`$ and count the multiples of $`t`$ through $`n`$. Overcounting repeated roots only enlarges the estimate, giving
```math
 \frac{R_\alpha(p)}n\le
 \sum_{y:\,P(y)=0}\sum_{\substack{t\le n\\t\mid i_p(y)}}
              \frac{\varphi(t)}t.                                      \tag{3}
```
Let $`S_y`$ be the largest divisor of $`i_p(y)`$ supported on primes at most $`N^{1/32}`$, with their full multiplicities. For every fixed $`T\ge2`$, if $`S_y>T`$ then successive multiplication of its prime factors produces some divisor $`t`$ with $`T<t\le T N^{1/32}`$. For large enough $`X`$ all those divisors lie in (2). Consequently
```math
 \limsup_{X\to\infty}\mathbb P_X\{\exists\, y:S_y>T\}
         \ll_\alpha \sum_{t>T}\frac1{t\varphi(t)}
                \ \longrightarrow\ 0.                                 \tag{4}
```
For example $`\varphi(t)\ge\sqrt{t/2}`$ proves convergence. Write $`\tau(s)`$ for the divisor count. On the complement of the event in (4), each $`S_y`$ is an integer at most $`T`$ dividing its own residual index. By (2), a union over integers $`s\le T`$ with $`\tau(s)>D`$, followed by $`T\to\infty`$ for each fixed $`D`$, gives
```math
 \limsup_{X\to\infty}\mathbb P_X\{\exists\, y:\tau(S_y)>D\}
              \ll_\alpha\sum_{\tau(s)>D}\frac1{s\varphi(s)} .           \tag{5}
```

The larger prime factors are controlled even without the power-residue condition. Let $`V_p`$ count the distinct primes in $`(N^{1/32},N]`$ dividing $`p-1`$. Any divisor in (3) uses at most 32 of these primes, counted with multiplicity. Its part supported on them has at most $`(1+V_p)^{32}`$ possibilities by padding an ordered list with ones. For each fixed integer $`j\ge1`$, expand the binomial coefficient $`\binom{V_p}j`$ over products of $`j`$ distinct primes in this interval. All the moduli are at most $`N^j`$ and Brun–Titchmarsh bounds the dyadic proportion for the progression one by $`C/\varphi(m)`$ with an absolute $`C`$ as $`X\to\infty`$. The sum of $`1/(\ell-1)`$ over the interval is bounded by an absolute constant by Mertens' theorem. Thus
```math
 \limsup_{X\to\infty}\mathbb P_X\{V_p\ge j\}
 \le \limsup_{X\to\infty}\mathbb E_X\binom{V_p}j
 \le C\,\frac{C_1^j}{j!}.                                              \tag{6}
```
This estimate treats primes all the way to the maximum permitted label. [Brun–Titchmarsh, Lemma 2.6](https://www.numdam.org/item/10.5802/jtnb.1024.pdf#page=6)

## The divisor-count tail

For real $`s\ge2`$, taking the Euler product yields
```math
 \ln\sum_{m\ge1}\frac{\tau(m)^s}{m\varphi(m)}
 \ll s\ln(2s)\,2^{s/2}.                                                 \tag{7}
```
Indeed each local nonconstant coefficient is bounded by $`2(\nu+1)^s/\ell^{2\nu}`$ at exponent $`\nu`$. For $`\ell>2\cdot2^{s/2}`$, use $`\nu+1\le2^\nu`$ and sum a geometric series, giving $`O(2^s/\ell^2)`$ in the local logarithm. Summing even over all integers in that range costs $`O(2^{s/2})`$. At smaller primes the full local logarithm is $`O(s\ln(2s))`$ since $`\sum_{\nu\ge1}(\nu+1)^s/4^\nu\le\exp(Cs\ln(2s))`$, by comparison with the gamma integral. There are at most $`2\cdot 2^{s/2}`$ such primes. In (5) insert $`\tau(m)^s/D^s`$ and take $`s=(2/\ln2)(\ln\ln D-3\ln\ln\ln D)`$ for large $`D`$. Equations (5) and (7) give a log upper probability of at most $`-(2/\ln2-o(1))\ln D\,\ln\ln D`$.

Finally, (3) is bounded by $`d(1+V_p)^{32}\max_y\tau(S_y)`$, assigning zero if there is no root. At fixed large $`B`$ allow $`(1+V_p)^{32}\le\exp(\sqrt{\ln B})`$. The complementary upper proportion given by (6) has logarithm less than $`-C\ln B\ln\ln B`$ for every fixed $`C`$ once $`B`$ is sufficiently large. For the remaining primes, $`R_\alpha(p)>B\ln p`$ requires some $`\tau(S_y)>c_\alpha B\exp(-\sqrt{\ln B})`$, since $`n/\ln p\to1/\ln2`$. The logarithm of this threshold is $`(1-o(1))\ln B`$. This proves (1) with the stated order of limits.
