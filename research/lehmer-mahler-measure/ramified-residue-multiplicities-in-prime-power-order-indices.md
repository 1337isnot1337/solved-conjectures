# Repeated roots modulo a prime force growth at a power of that prime

Let $`\alpha`$ be a nontorsion algebraic unit, with monic minimal polynomial $`P`$ of degree $`d`$. Denote its conjugates by $`z_i`$, put $`h=\log M(\alpha)`$ and $`\Gamma=\sum_{i\lt j}|\log|z_i|-\log|z_j||\le 2(d-1)h`$. Over an algebraic closure of $`\mathbb F_p`$, let $`m_z`$ be the **algebraic multiplicities** of the distinct roots of $`P\bmod p`$, and write $`r_p`$ for their number.

For every $`Q=p^a`$ with $`a\ge1`$ for which $`\mathbb Q(\alpha^Q)=\mathbb Q(\alpha)`$,
```math
 \log p\sum_z(m_z-1)\min\left(1,\frac{m_z}{Q-1}\right)
 \le \frac{2\log[\mathbb Z[\alpha]:\mathbb Z[\alpha^Q]]}{Q-1}
 \le \frac{Q\Gamma+d\log d-\log|\mathop{\mathrm{disc}}P|}{Q-1}.        \tag{1}
```

If every $`p`$-power preserves the degree, put $`g=(\log p-\Gamma/d)_+`$. Then
```math
                \frac{r_p}{d}\ge
                   \frac{g^2}{4p\log p\log(pd)} .                      \tag{2}
```
For fixed $`p`$ and degrees tending to infinity, $`r_p=o(d/\log d)`$ therefore forces $`\liminf M(\alpha)\ge\sqrt p`$. In particular all Salem numbers below the plastic number have at least $`c d/\log(2d)`$ distinct geometric residue roots at two, with an absolute $`c>0`$. Salem units preserve degree at every power: a quotient of two distinct conjugates cannot be torsion, since an embedding of the normal closure taking its numerator to the Salem number takes its denominator to a conjugate of strictly smaller modulus. More generally, the full Lehmer infimum can be tested on units without torsion quotients of distinct conjugates, by successive field norms. [Measure-preserving reduction](exact-mahler-measures-under-repeated-dyadic-substitution.md). [Power-order index and the angular growth rate](near-linear-prime-times-detect-the-growth-of-power-order-indices.md).

## The local index increment

Fix a place over $`p`$ of a splitting field, with $`v(p)=1`$. For a root in the fiber of $`z`$, the absolute ramification index of $`\mathbb Q_p(z_i)`$ is at most $`m_z`$. Indeed its inertia conjugates all have the same residue, and their number is this ramification index. The Teichmüller lift of $`z`$ belongs to the maximal unramified subfield of the individual root field. Hence two roots in this fiber have quotient $`\gamma`$ with $`v(\gamma-1)\ge1/m_z`$. This works even when the splitting-field ramification index is much larger.

Put $`x=\gamma-1`$. Since $`Q=p^a`$, the polynomial $`((1+X)^Q-1)/X`$ reduces modulo $`p`$ to $`X^{Q-1}`$. All other coefficients are divisible by $`p`$. Substitution of $`x`$ therefore gives
```math
       v\left(\frac{\gamma^Q-1}{\gamma-1}\right)
\ge \min\left(1,\frac{Q-1}{m_z}\right).
```
The power-basis index is the absolute product of the difference quotients $`(z_i^Q-z_j^Q)/(z_i-z_j)`$ over unordered pairs. All factors are integral. Taking just the pairs in common residue fibers and summing proves the first half of (1). Remak's discriminant bound on $`P_{\alpha^Q}`$, divided by $`|\mathop{\mathrm{disc}}P|`$, gives the other half. The earlier native discriminant estimate weights roots by their inverse ramification indices; here taking successive $`p`$th powers compensates for ramification at the cost recorded in (1). [Native residue estimate](powered-discriminants-and-spacing-of-integral-trace-iterates.md#local-residue-counts-and-the-absolute-discriminant). [Remak's inequality (1.4)](https://doi.org/10.1017/S001309159900098X).

## Distinct residues and detection at prime times

The left side of (1) before multiplication by $`\log p`$ is at least $`d-r_p Q`$: discard the fibers of size below $`Q`$, and each remaining fiber contributes its size minus one. Suppose $`g>0`$. After using $`|\mathop{\mathrm{disc}}P|\ge1`$ and dividing by $`d`$, (1) implies
```math
             g\le\frac{\log d+\log p}{Q}
                     +\frac{r_p Q}{d}\log p.
```
Take the smallest $`p`$-power at least $`2\log(pd)/g`$. It is smaller than $`2p\log(pd)/g`$. This proves (2). In the Salem assertion take $`p=2`$ and note that the plastic number is strictly less than $`\sqrt2`$.

Keeping the native discriminant in (1) replaces $`\log(pd)`$ in the denominator of (2) by $`\log p+(\log d-d^{-1}\log|\mathop{\mathrm{disc}}P|)_+`$. Thus at any fixed prime under a fixed positive gap between $`\log p`$ and $`\Gamma/d`$, a bounded logarithmic discriminant defect even forces a positive proportion of distinct residues.

For $`Q=p`$ the estimate detects multiplicity at the actual **prime time** $`p`$. For example fix $`0<\eta\le1`$, and let $`N_p(\eta)`$ be the number of roots counting multiplicity in fibers of size at least $`\max(2,\eta p)`$. Since $`m-1\ge m/2`$ in these fibers,
```math
 \frac{N_p(\eta)}d\le
    \frac{2}{\eta\log p}
        \left(\frac{p}{p-1}\frac{\Gamma}{d}
                         +\frac{\log d}{p-1}\right).                  \tag{3}
```
Consequently, for any fixed measure ceiling and $`\log d\ll p\le Cd`$ with $`p\to\infty`$, only $`O_{C,\eta,M}(d/\log p)`$ roots lie in fibers of size $`\eta p`$ or more. Conversely a positive proportion there forces $`h\gg_\eta\log p`$ up to a bounded additive error (with the implicit lower-bound constant also depending on that proportion). This concerns the full algebraic multiplicity, which can be large even when there is just one Jordan block over the given eigenvalue.

## Actual reciprocal units show why the power hypothesis matters

Let $`L(X)=X^{10}+X^9-X^7-X^6-X^5-X^4-X^3+X+1`$ be Lehmer's Salem polynomial with exterior root $`\lambda<\sqrt2`$. Every $`L(X^{2^k})`$ is irreducible. Indeed $`17`$ is a simple root of $`L`$ modulo $`23`$ and is a nonsquare there. The Hensel embedding into $`\mathbb Q_{23}`$ shows that $`\lambda`$ is not a square in $`\mathbb Q(\lambda)`$. Its positive real embedding also excludes minus four times a fourth power. The binomial irreducibility criterion in the tower then applies for each $`k`$. [Capelli criterion and substitution](exact-mahler-measures-under-repeated-dyadic-substitution.md#the-exceptional-quartic-and-its-two-quadratic-repairs).

These are monic irreducible reciprocal unit polynomials of degrees $`10\cdot2^k`$, all with measure $`\lambda`$. Their reductions at two have at most ten distinct roots, since $`L(X^{2^k})\equiv L(X)^{2^k}\pmod 2`$. Thus (2) fails without controlling the degree of the relevant power. These higher root extractions have several exterior conjugates. For the original Salem problem, (1) and (2) leave open the case where all tested residue multiplicities are small. [Exact multiplicity and binomial checks](verify_ramified_power_order_multiplicities.py).
