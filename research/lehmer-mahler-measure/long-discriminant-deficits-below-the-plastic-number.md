# Long discriminant deficits below the plastic number

Let $`f(X)=X^3-X-1`$, $`g(X)=X^3f(1/X)`$, and let $`P_H`$ be the Salem minimal polynomial dividing $`(X^Hf-g)/(X-1)`$ for $`H\ge8`$. Write $`N=\deg P_H`$, $`\lambda_H=M(P_H)`$ and $`D=\log|\mathop{\mathrm{disc}}(P_H)|/(2N)`$. Then $`N=H+O(1)`$ and $`\lambda_H`$ tends from below to the plastic number $`\vartheta`$ (the real root of $`f`$). For $`30\mid H`$ the quotient itself is irreducible and $`N=H+2`$. Indeed its Coxeter index is $`H+2\equiv2\bmod30`$. In general the other factors come from a fixed finite list of cyclotomic polynomials. The approach from below also follows by evaluating $`X^Hf-g`$ at $`\vartheta`$ and any fixed point just below it and above one. [Gross, Hironaka and McMullen, Theorem 1.1 and Corollaries 1.3–1.4](https://people.math.harvard.edu/~ctm/papers/home/text/papers/en/en.pdf#page=2).

For a root $`z_i`$ put $`w_i=z_i/\max(1,|z_i|)^2`$. Use the statistic
```math
 Y_\ell=\frac{\sum_i|w_i|^{2\ell}-|\sum_i w_i^\ell|^2}{2N},\qquad
 T_K(S)=\frac1K\sum_{m=1}^K\sum_{\substack{1\le j\le16N\\mj\notin S}}
              \frac{e^{-j/(4N)}}j\,Y_{mj}.
```
Fix $`0<\beta<1/3`$. **For a density-one set of indices $`H`$, simultaneously for all integers $`1\le K\le\exp((\log H)^\beta)`$ and every set $`|S|\le KD^2/(8\pi^2)`$,**
```math
 T_K(S)=\bigl(1/2+o(1)\bigr)\log N .
```
This also holds at relative density one inside $`H\equiv0\bmod30`$. The estimate exceeds $`D/4`$ throughout that range. It rules out a uniform first crossing at $`K=O(D)`$ for Salem measures bounded by $`\vartheta`$. A bound restricted to measures approaching one would still suffice for Lehmer's conjecture. [Discriminant deficit and the erasure budget](the-discriminant-forces-a-high-frequency-deficit-in-short-power-traces.md).

## The compact traces as Fourier coefficients

On the unit circle write $`e^{i\psi(\theta)}=f(e^{i\theta})/g(e^{i\theta})`$. Both polynomials are nonvanishing there, their ratio has modulus one, and we take a continuous real argument on the real line. Its derivative is bounded and periodic. The lift $`F_H(\theta)=H\theta+\psi(\theta)`$ is strictly increasing for large $`H`$. The compact roots of the numerator, including $`1`$, correspond exactly to $`F_H(\theta)\in2\pi\mathbb Z`$ on one circle. They are simple by strict positivity of $`F'_H`$. Also $`\psi`$ has winding one, since $`f`$ has two roots inside the disk and $`g`$ has one. Thus there are $`H+1`$ compact roots of the numerator.

Define the fixed Fourier coefficients
```math
 c_{k,d}=\frac1{2\pi}\int_0^{2\pi}e^{-ik\psi(\theta)}e^{-id\theta}\,d\theta,
 \qquad
 b_\ell=\frac1{2\pi}\int_0^{2\pi}\psi'(\theta)e^{i\ell\theta}\,d\theta .
```
For $`\ell>0`$ the sum $`A_H(\ell)`$ of the $`\ell`$th powers of those compact roots is exactly
```math
 A_H(\ell)=b_\ell+
       \sum_{k\in\mathbb Z\setminus\{0\}}\frac{\ell}{k}\,c_{k,kH-\ell}.
```
Indeed integrate the periodic comb $`\sum_k e^{-ikF_H}`$, with normalized measure $`F'_H(\theta)d\theta/(2\pi)`$, against $`e^{i\ell\theta}`$. The $`k=0`$ term is $`b_\ell`$ since the constant $`H`$ has zero Fourier coefficient at $`\ell>0`$. Integration by parts for $`k\ne0`$ gives the factor $`\ell/k`$. One may first use Abel weights $`r^{|k|}`$ and let $`r\uparrow1`$. Substitution through $`F_H`$ gives the ordinary approximate identity on each branch. Periodicity cancels the integration-by-parts boundary terms.

Parseval and the common annulus on which $`f/g`$ and $`g/f`$ are both analytic give, for fixed $`c,C>0`$,
```math
 \sum_{d\in\mathbb Z}|c_{k,d}|^2=1,\qquad
 |c_{k,d}|\le \exp(C|k|-c|d|).
```
The second estimate follows by taking either circular contour $`|z|=e^{\pm c}`$ for the Laurent coefficient of $`(g/f)^k`$. It also gives absolute convergence in the comb identity for all sufficiently large $`H`$.

Work on $`X\le H\le2X`$ and put $`K_*=\lceil\exp((\log(2X))^\beta)\rceil`$. For $`1\le m\le2K_*`$, $`1\le j\le16N`$ and $`\ell=mj`$, choose a nearest integer $`k`$ to $`\ell/H`$, choosing either at a tie. It satisfies $`0\le k\le 32m`$ for large $`X`$. Every other nonzero index $`k'`$ has $`|k'H-\ell|\ge H/2`$. For $`|k'|\le128K_*`$ the annular bound gives total error $`O(e^{-c'H})`$ after summing, since $`K_*=H^{o(1)}`$. For $`|k'|>128K_*`$ the distance is at least $`H|k'|/2`$ for large $`X`$, giving the same bound. This proves the estimate also at a tie and when zero is the nearest index. The term $`b_\ell`$ is uniformly bounded.

Passing to the reflected trace $`R_H(\ell)=\sum_iw_i^\ell`$ removes the root one and at most a bounded number of cyclotomic roots (all the compact roots are simple). The two real conjugates contribute $`2\lambda_H^{-\ell}`$. Hence $`R_H(\ell)=O(1)`$ if the nearest index is zero. Otherwise, uniformly throughout the stated range,
```math
 R_H(\ell)=\frac{\ell}{k}\,c_{k,kH-\ell}+O(1).
```

## Averaging the sampled coefficients over the exponent

Discard the exponential cutoff for the nonnegative trace energy and set
```math
 E_m(H)=\frac1N\sum_{j\le16N}\frac{|R_H(mj)|^2}{j}.
```
The uniform error $`O(1)`$ in the trace contributes $`O(\log H/H)`$ after using $`|a+b|^2\le2|a|^2+2|b|^2`$. For a nonzero nearest index $`\ell/k\le3H/2`$ and $`1/j=m/\ell\le2m/(kH)`$. Each retained frequency has $`d=kH-mj`$, so for any fixed $`H,k,m`$ each $`d`$ is used at most once. Dropping the remaining range restrictions gives
```math
 E_m(H)\ll\frac{\log H}{H}+
       \sum_{1\le k\le32m}\frac{m}{k}
       \sum_{\substack{d\in\mathbb Z\\m\mid kH-d}}|c_{k,d}|^2.
```
The coefficients on the right are independent of $`H`$. Take $`H`$ uniformly in $`[X,2X]`$, either among all integers or among the multiples of 30. For any $`d`$ the probability of $`m\mid kH-d`$ is at most
```math
 \frac{30\gcd(k,m)}m+O(1/X).
```
In the restricted progression write $`H=30t`$. If solvable the condition picks one residue class of $`t`$ modulo $`m/\gcd(30k,m)`$, and $`\gcd(30k,m)\le30\gcd(k,m)`$. The same count without the factor 30 applies to unrestricted $`H`$.

By Parseval the mean energy is consequently
```math
 \mathbb E E_m(H)\ll
 \sum_{k\le32m}\frac{\gcd(k,m)}{k}+
 O\!\left(\frac{m\log(2m)+\log X}{X}\right)
 \ll \tau(m)\log(2m)
```
uniformly for $`m\le2K_*`$. For the second inequality use $`\gcd(k,m)=\sum_{a\mid k,\,a\mid m}\varphi(a)`$ and sum the harmonic series on multiples of $`a`$. Here $`\tau(m)`$ counts positive divisors. Since $`\sum_{m\le M}\tau(m)\le M(1+\log M)`$, every initial energy average has expectation $`O(\log^2(2M))`$.

To control *all* initial averages up to $`K_*`$, bound each by twice the average at the next power of two. All energies are nonnegative. The expectation of the sum of these dyadic averages, including the last one, is $`O(\log^3(2K_*))=O((\log X)^{3\beta})`$. Fix $`3\beta<\gamma<1`$. Markov's inequality shows that outside a proportion $`O((\log X)^{3\beta-\gamma})`$ of either sample,
```math
 \max_{K\le K_*}\frac1K\sum_{m\le K} E_m(H)\le(\log X)^\gamma .
```
Summing exceptional counts on dyadic intervals yields the claimed natural density, including the relative density in the progression.

## The positive term, the erasures and the crossing time

The radial diagonal in $`Y_{mj}`$ has $`N-2`$ unit terms and two nonnegative terms at most one. Also $`\sum_{j\le16N}e^{-j/(4N)}/j=\log N+O(1)`$, since replacing the exponential by one changes the harmonic sum by at most four. Therefore, on the density-one set just obtained, uniformly in $`K\le\exp((\log H)^\beta)`$,
```math
 T_K(\varnothing)\ge\tfrac12\log N-O(1)-\tfrac12(\log X)^\gamma .
```
For fixed $`m`$ every erased frequency removes at most one $`j`$. Since $`Y_\ell\le1/2`$, the possible loss is at most one half of the first $`|S|`$ harmonic terms, also when $`S`$ depends on all the roots and on $`K`$. Hadamard's inequality on the Vandermonde matrix gives
```math
 D\le\tfrac12\log N+(1-1/N)\log\lambda_H
       \le \tfrac12\log N+O(1).
```
Thus $`\log(2+|S|)=O(\log(2K)+\log\log N)=o(\log N)`$ under the erasure budget. This proves the uniform lower bound with leading coefficient one half. The matching upper bound follows by dropping all negative trace-square terms and bounding the full diagonal by $`\tfrac12\log N+O(1)`$. In particular every allowed statistic strictly exceeds $`D/4`$ for large $`H`$.

On $`30\mid H`$ the scale itself satisfies $`D=\tfrac12\log H+O(1)`$. Indeed at a unit root $`z=e^{i\theta}\ne1`$ of the irreducible quotient,
```math
 |P_H'(z)|=\frac{|f(z)|\,[H+\psi'(\theta)]}{|z-1|}.
```
There are $`N-2`$ such roots, $`|f|`$ is bounded above and away from zero there, and $`|P_H(1)|=|7-H|`$. Consequently the log of the product of the compact denominators is $`\log H+O(1)`$ after dividing out $`|1-\lambda_H||1-\lambda_H^{-1}|`$. The expanding real root has $`|P_H'(\lambda_H)|\asymp\lambda_H^H`$ by differentiation. Here $`H\lambda_H^{H-1}f(\lambda_H)=Hg(\lambda_H)/\lambda_H=O(H)`$, while $`f'(\lambda_H)`$ stays positive and bounded away from zero. Reciprocity gives $`|P_H'(\lambda_H^{-1})|=\lambda_H^{2-N}|P_H'(\lambda_H)|`$. The two real logarithms together are $`O(H)`$. The derivative product formula for the discriminant gives the assertion. Thus even on an irreducible progression with discriminant scale known up to an additive constant, no fixed multiple of that scale bounds the first crossing.
