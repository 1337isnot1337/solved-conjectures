# The cost of cyclotomic corrections to a Salem mark

An arithmetic denominator can make the conjugates of a proposed Salem mark small. It also introduces fractional traces that an auxiliary part must correct to integers. The correction has a lower bound visible on a finite cyclic group. Even for one fixed Salem number there are marks whose conjugates at **every** archimedean place tend to zero while the total variation needed for **any** correction tends to infinity. This tests the passage from an individual marked calculation to the bounded Fourier cost needed for a Salem gap. The construction allows other marks for the very same number.

Fix a Salem number $`\lambda`$, put $`E=\mathbb Q(\lambda)`$, $`O=\mathbb Z[\lambda]`$, and let $`A\in E`$ be nonzero. The embeddings of $`E`$ are taken in the distinguished complex realization. Denote by $`\sigma_-`$ the embedding taking $`\lambda`$ to $`\lambda^{-1}`$. Write $`O^\vee`$ for the trace dual of $`O`$. The phase
```math
 f_A(k)=\exp\big(2\pi i\,\mathrm{Tr}_{E/\mathbb Q}(A\lambda^k)\big)
```
is periodic for $`k\in\mathbb Z`$. Indeed $`mA\in O^\vee`$ for a positive integer $`m`$, and $`\lambda`$ is a unit in $`O/mO`$. For a periodic function $`f`$ let $`\|f\|_{\mathrm W}`$ be the sum of the absolute values of its normalized discrete Fourier coefficients, unchanged by passing to a multiple period.

## Forced atoms of a general correction

Suppose a finite complex measure $`\nu`$ on the circle satisfies $`A\lambda^k+\widehat\nu(k)\in\mathbb Z`$ for every $`k\ge0`$, with $`\widehat\nu(k)=\int z^k\,d\nu(z)`$. Then
```math
 \|\nu\|_{\mathrm{TV}}\ \ge
 \ \sum_{|\sigma\lambda|=1}|\sigma A|
       +\frac{1}{2\pi}\log\|f_A\|_{\mathrm W}.
 \tag{1}
```
In particular arbitrary extra rotations or continuous corrections cannot dilute the second term. This complements the [effective gap under bounded variation](an-effective-fourier-gap-for-integral-axial-correlations.md).

Subtract from $`\nu`$ the atoms of weights $`\sigma A`$ at the unit conjugates and $`\sigma_-(A)`$ times the Poisson probability measure with Fourier coefficients $`\lambda^{-|k|}`$. Call the remainder $`\mu`$. On the nonnegative times its coefficients differ from $`-\mathrm{Tr}(A\lambda^k)`$ by integers. Use the convolution exponential $`\exp_*(\eta)=\sum_{j\ge0}\eta^{*j}/j!`$, with unit $`\delta_1`$. Taking the atomic part is a unital algebra homomorphism because a convolution with an atomless measure has no atoms. Also, all atoms of a measure are recovered from its nonnegative Fourier coefficients by averaging $`\widehat\eta(k)z^{-k}`$ over $`0\le k<N`$ and taking the limit.

Apply these facts first to $`\exp_*(2\pi i m\mu)`$. Its nonnegative Fourier coefficients are one, so its atomic part is $`\delta_1`$. Therefore $`\widehat{\mu_{\rm at}}(k)\in m^{-1}\mathbb Z`$ for every integer $`k`$. This sequence is uniformly almost periodic, being the uniform limit of finite trigonometric sums. It has an actual positive period: choose a nonzero approximate period with uniform error less than $`1/m`$. Such periods exist by simultaneous recurrence for finitely many phases and the absolute summability of the remaining atoms. Hence $`\mu_{\rm at}`$ has finite support at roots of unity, by uniqueness of Fourier coefficients. These are disjoint from the unit Salem conjugates.

Now apply the same atomic projection to $`\exp_*(2\pi i\mu)`$. Its nonnegative coefficients are $`\overline{f_A(k)}`$. Their periodic discrete Fourier expansion and the one-sided atom formula show that the atomic part has variation $`\|f_A\|_{\mathrm W}`$. This is at most $`\exp(2\pi\|\mu_{\rm at}\|_{\mathrm{TV}})`$ by the convolution series. Adding the disjoint mandatory atoms proves (1). A witness always exists for this $`A`$: choose a real periodic lift of $`-\mathrm{Tr}(A\lambda^k)`$ modulo one, represent it by its finite Fourier atoms, and add back the Salem atoms and Poisson measure.

## The exact finite-field moment and the exceptional residues

Let $`\mathfrak p`$ be a maximal ideal of $`O`$, let $`k_0=O/\mathfrak p`$ have order $`Q`$, and let $`H=\langle\bar\lambda\rangle`$ have order $`T`$. A residue class of marks in $`\mathfrak p^\vee/O^\vee`$ is an additive character of $`k_0`$ through the trace modulo $`\mathbb Z`$. This identification is onto by duality of the finite-index lattice inclusion. Fix a nontrivial additive character $`\psi`$ of $`k_0`$ and write all these characters as $`x\mapsto\psi(bx)`$ with $`b\in k_0`$. The phase $`f_b`$ restricted to $`H`$ is $`x\mapsto\psi(bx)`$. Its cyclic Fourier coefficients, denoted $`c_{b,\chi}`$ for $`\chi\in\widehat H`$, satisfy
```math
 \frac1Q\sum_{b\in k_0}\sum_{\chi\in\widehat H}|c_{b,\chi}|^4
       =\frac{2T^2-T}{T^3}.
 \tag{2}
```
To see this, expand the four normalized sums over $`H`$. Additive orthogonality imposes $`x_1+x_2=x_3+x_4`$ and multiplicative orthogonality imposes $`x_1x_2=x_3x_4`$. The two unordered pairs are equal since both are the roots of the same quadratic. Of the $`T^2`$ ordered choices of the first pair, $`T`$ are diagonal. This proves the formula in every characteristic.

Parseval gives $`\sum_\chi|c_{b,\chi}|^2=1`$. Interpolation yields $`\sum_\chi|c_{b,\chi}|^4\ge\|f_b\|_{\mathrm W}^{-2}`$. Write $`C`$ for an upper budget on the **torsion atom variation** of a correction. The fraction of residue classes with even one representative satisfying that budget is at most
```math
 \left(\frac2T-\frac1{T^2}\right)e^{4\pi C}.
 \tag{3}
```
Indeed (1) and its proof require $`\|f_b\|_{\mathrm W}\le e^{2\pi C}`$. The same budget bound applies if one allows all finite measures of total variation at most $`C`$. Formula (2) averages over residue classes of marks. Geometric genus weights are a different measure.

For fixed $`\lambda`$ take any sequence of distinct prime ideals with norms tending to infinity. Their orders $`T`$ tend to infinity, since a bounded order would require the prime to contain one of finitely many fixed nonzero $`\lambda^j-1`$. The point sets $`\mathfrak p^\vee/O^\vee`$ equidistribute in the fixed real torus $`(E\otimes\mathbb R)/O^\vee`$. The character indexed by $`x\in O`$ has average zero on this group unless $`x\in\mathfrak p`$, and each fixed nonzero $`x`$ lies in only finitely many prime ideals. The torus Fourier criterion proves the assertion. For each fixed small box about zero in the Minkowski embedding a positive limiting proportion of classes has a representative in this box. By (3) an arbitrarily small fraction admits a correction under a fixed budget. Taking successively smaller boxes and larger budgets proves the claim in the opening paragraph. The case $`b=0`$ has a trivial phase and cannot provide that obstruction.

## A bound for each nonzero mark on a residue norm circle

Take a field $`k_0`$ of square order $`Q=q^2`$, and assume $`H`$ belongs to the norm-one subgroup over $`\mathbb F_q`$. Write $`M_b=\|f_b\|_{\mathrm W}`$. For every $`b\ne0`$,
```math
 M_b^4\ \ge\ \frac{T^2(T-1)}{4Q}.
 \tag{4}
```
Indeed $`M_{bu}=M_b`$ for $`u\in H`$ by translating the argument. Every $`v\in H+H`$ therefore satisfies $`M_{bv}\le M_b^2`$ by pointwise multiplication and submultiplicativity. For $`s=x+y\ne0`$, with $`x,y\in H`$, the conjugation $`\bar x=x^q=x^{-1}`$ gives $`xy=s/\bar s`$. Thus a nonzero sum determines an unordered pair, and at most $`T`$ of the $`T^2`$ ordered pairs sum to zero. Consequently $`|H+H|\ge (T^2-T)/2`$. Applying (2) and interpolation just to the $`|H+H|`$ distinct residues $`bv`$ proves (4). In particular when $`T=q+1`$, every nonzero residue requires torsion variation at least $`\log(q)/(8\pi)-O(1)`$. For a full multiplicative group over any finite field, the same reasoning with the single orbit $`bH`$ gives $`M_b^2\ge T^2/(2Q)`$.

There is a version with other coprime denominator factors already present. Suppose the trace character of $`A`$ factors through $`O/(\mathfrak a\mathfrak p)`$, with $`\mathfrak a+\mathfrak p=O`$, and has nontrivial $`\mathfrak p`$-component. If $`\lambda^N=1\bmod\mathfrak a`$ and $`T\nmid N`$, the phase for $`(\lambda^N-1)A`$ is $`f_A(k+N)/f_A(k)`$. Its Fourier norm is at most $`\|f_A\|_{\mathrm W}^2`$ and its residue is nonzero at $`\mathfrak p`$ alone. Under the norm-circle hypotheses (4) therefore forces the original torsion cost to be at least $`(16\pi)^{-1}\log(T^2(T-1)/(4Q))`$ when the logarithm is positive. No bound here applies to every choice of denominator or supplies a mark of uniformly bounded cost.

For the root of $`S=X^4-X^3-X^2-X+1`$ the reductions at $`2,5,41`$ are irreducible and give full norm circles of orders $`5,26,1682`$ respectively. These assertions can be checked by factoring $`S`$ and taking the multiplicative order of the residue of $`X`$ in each quartic field. At $`2`$ and $`5`$ direct enumeration gives respectively $`45`$ and $`1326`$ ordered quadruples in (2).

The same obstruction applies to a general non-torsion algebraic unit $`\alpha`$ if one prescribes the entire expanding sequence $`\sum_{|\sigma\alpha|>1}(\sigma A)(\sigma\alpha)^k`$ in place of $`A\lambda^k`$. Each strictly contracting conjugate has powers on nonnegative indices represented by a rotated Poisson probability measure. Subtract these measures and the mandatory atoms at the unit conjugates to obtain the same trace correction. Equations (1)–(3) and the equidistribution argument then apply with $`\mathbb Z[\alpha]`$ in place of $`O`$. This leaves the existence of a useful choice of $`A`$ for all small-measure units unresolved.
