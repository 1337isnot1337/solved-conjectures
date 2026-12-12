# When the zeros in a fixed disk come from one algebraic binary return

Let $`p`$ be an odd prime, $`n=\lceil\log_2p\rceil`$, and $`x\in\mathbb F_p^\times`$. Give a zero digit weight one and each signed digit weight $`z/2`$. The length-$`n`$ return polynomial of the affine walk, and its characteristic-zero counterpart at an algebraic unit $`\alpha`$, are
```math
 D_y(z)=\sum_{\substack{F\in\{-1,0,1\}[T]_{\lt n}\\F(y)=0}}
                (z/2)^{|\mathrm{supp}\,F|},\qquad y=x\ \text{or}\ \alpha .
```
Here the indexing set consists of all signed coefficient strings of length $`n`$, including the zero word. Write $`N_y(R)`$ for the number of zeros of $`D_y`$ in the closed disk of radius $`R`$, with multiplicity. A single fixed disk with $`N_x(R)\lt nR/4096`$ would give a positive lower bound for the original collision entropy per bit, uniformly at all sufficiently large eligible marks. We give a simultaneous comparison for the actual return polynomials on both sides of this test. [Return coefficient and fixed-disk criterion (5a)](where-the-complex-zeros-of-the-original-binary-return-accumulate.md#finite-bounds-and-the-converse-at-the-original-width)

## One sieve for all multipliers and all radii

Fix $`0<\lambda_0\le\lambda\le1/2`$. With natural logarithms put
```math
 s(t)=-t\ln t-(1-t)\ln(1-t)+t\ln2,\qquad
 \xi=\frac{s(\lambda_0)+s(\lambda)}{\ln2}.
```
Assume $`\xi<1`$. On each dyadic interval $`X<p\le2X`$ there are at most $`X^{\xi+o(1)}`$ exceptional primes. The error is for fixed cutoffs as $`X\to\infty`$. At every other prime, **simultaneously for every nonzero multiplier** $`x`$, the following alternatives are determined by the existence of a nonzero signed return of weight at most $`\lfloor\lambda_0 n\rfloor`$.

- If there is no such return, $`D_x`$ is zero-free throughout $`|z|\le\lambda_0/(4\mathrm e)`$.
- If such a return exists, there is one monic irreducible unit polynomial $`P`$ with $`P(x)=0\bmod p`$ that occurs as a factor of a signed word of weight at most $`\lfloor\lambda n\rfloor`$ and width $`n`$. At any complex root $`\alpha`$ of $`P`$, every signed return indicator through this weight agrees with the one at $`x`$. In particular the Taylor coefficients of $`D_\alpha`$ and $`D_x`$ agree through degree $`\lfloor\lambda n\rfloor`$.

For the second alternative put
```math
 \delta_\lambda(R)=
       \left(\frac{2\mathrm e R}{\lambda}\right)^{\lambda/(48R)} .
```
For every $`0<R\le\lambda/128`$ and both ordered pairs $`(y,y')=(x,\alpha),(\alpha,x)`$ we have
```math
 N_y((1-\delta_\lambda(R))R)\ \le\ N_{y'}(R)
                       \le\ N_y((1+\delta_\lambda(R))R).                \tag{1}
```
The same prime set, multiplier and source work for the whole range, including radii depending on the prime. For $`\lambda_0=\lambda=1/16`$ the exceptional count is at most $`X^{0.82}`$ for all sufficiently large $`X`$. This gives (1), or a zero-free disk, at every $`R\le1/2048`$. The two cutoffs permit $`\lambda`$ to approach the solution of $`s(\lambda)=\ln 2`$ from below if the smaller zero-free radius is allowed to decrease. Taking $`X`$ through powers of two produces a set of primes of relative density one.

To prove this, take the catalogue of all nonzero signed words with width at most $`N=\lceil\log_2(2X)\rceil`$ and weight at most $`\lfloor tN\rfloor`$. Its size is bounded by $`(N+1)e^{Ns(t)}`$ by summing $`\binom Nj2^j`$. Strip initial powers of $`T`$, normalize the leading sign, and collect the distinct monic irreducible factors. Each is a unit polynomial, has degree at most $`N`$, and has Mahler measure at most $`\sqrt N`$. Indeed the constant and leading coefficients after stripping are $`\pm1`$, and Jensen's inequality bounds the Mahler measure of the whole word by its coefficient Euclidean norm. Each factor has Mahler measure at least one.

For a factor $`P`$ from the $`\lambda_0`$ catalogue and a **different** factor $`Q`$ from the $`\lambda`$ catalogue discard the prime divisors of $`\mathrm{Res}(P,Q)`$. This nonzero integer satisfies
```math
 \ln|\mathrm{Res}(P,Q)|
 \le(\deg P)(\deg Q)\ln2+(\deg Q)\ln M(P)+(\deg P)\ln M(Q).
```
This follows from $`|a-b|\le2\max(1,|a|)\max(1,|b|)`$ for each pair of roots. There are at most $`O(N)`$ prime divisors on the dyad for each pair. Each word supplies at most $`N`$ factors. These polynomial factors in the count give exactly the stated exponent $`\xi`$. At a surviving prime, any small returning word supplies a factor $`P`$ reducing to zero at $`x`$, since $`x\ne0`$. Every returning word in the larger catalogue must have the same factor, and every multiple of $`P`$ returns at $`x`$. This proves the coefficient assertion. Repeated copies of one factor in a word cause no ambiguity. If the order of $`x`$ exceeds $`\sqrt p`$, $`P`$ is nontorsion for large $`p`$. Indeed a cyclotomic index $`q`$ with $`\varphi(q)\le n`$ satisfies $`q\le2n^2`$ by the prime product for $`\varphi`$, whereas a reduction of one of its roots has order dividing $`q`$.

## Matching counts on nearby circles

Here is the finite estimate underlying (1). Suppose a marked unit $`\alpha`$ has all signed return indicators equal to those at $`x`$ through weight $`K<n`$, and put $`\mu=(K+1)/n`$. Native returns always reduce to modular ones. Thus on $`|z|\le2R`$,
```math
 |D_x(z)-D_\alpha(z)|
 \le\sum_{j>K}\binom nj(2R)^j
 \le 2\left(\frac{2\mathrm e R}{\mu}\right)^{K+1}
             \qquad(0\lt R\le\mu/128).                                    \tag{2}
```
The first inequality uses the $`2^{-j}`$ coefficient weight on each sign choice, and the second sums a geometric majorant. Applied instead to $`D_x-1`$ on $`|z|\le\lambda_0/(4\mathrm e)`$ when there is no small return, the same series has ratio at most $`1/4`$ and sum at most $`1/3`$. This proves the zero-free alternative.

For a radius $`R`$ as in (2), set $`\eta=\delta_\mu(R)<1/2`$. On **each** of the intervals $`[(1-\eta)R,R]`$ and $`[R,(1+\eta)R]`$ there is a radius $`s`$ where $`|D_\alpha|`$ everywhere on the circle exceeds the right hand side in (2). To see this, write $`f=D_\alpha`$, for which $`f(0)=1`$ and $`|f(z)|\le(1+|z|)^n`$. Jensen's formula at radius $`8R`$ bounds the number of roots in $`|z|<4R`$ by $`8nR/\ln2<12nR`$. Divide $`f`$ by the disk Blaschke factor for each of these roots to obtain a function $`g`$ with no zeros in $`|z|<4R`$. On the boundary $`|g|=|f|\le e^{4nR}`$, and $`|g(0)|\ge1`$. Harnack's inequality for $`4nR-\ln|g|`$ gives $`\ln|g|\ge-8nR`$ on $`|z|\le2R`$.

On $`|z|=s\le2R`$ the Blaschke factor for a root $`\rho`$ has modulus at least $`|s-|\rho||/(6R)`$. Over either interval of length $`\eta R`$, the mean of $`\ln(6R/|s-|\rho||)`$ is at most $`1+\ln(12/\eta)`$, with the maximum attained when $`|\rho|`$ is at the interval center. Summing first over the roots and then choosing $`s`$ in the interval therefore gives
```math
 \min_{|z|=s}|f(z)|\ge
       \exp[-12nR\ln(100/\eta)]
       \ >\ 2(2\mathrm e R/\mu)^{K+1}.                                 \tag{3}
```
Indeed with $`\theta=\ln(\mu/(2\mathrm eR))`$ the exponent cost on the left is $`12nR\ln100+(K+1)\theta/4\le(K+1)\theta/2`$, since $`R/\mu\le1/128`$. Also $`\theta>2\ln2`$. Rouché's theorem gives equal counts on each chosen circle. Monotonicity gives (1) with $`\mu`$ in place of $`\lambda`$, in both directions. Since $`\mu>\lambda`$ for $`K=\lfloor\lambda n\rfloor`$, this implies (1) as stated.

There is also an **every-prime** version. Given any marked monic irreducible unit polynomial $`P`$ of degree $`d`$ and $`H=\ln M(P)`$, every signed return indicator through weight $`1\le K\le n`$ is correct whenever
```math
                    d\ln K+(n-1)H<\ln p.                               \tag{4}
```
A nonzero native value of a word in that range has nonzero integer norm of modulus at most $`K^d e^{(n-1)H}<p`$, so cannot vanish at the modular mark. If $`K=n`$ the two polynomials are identical. Otherwise (1) holds at every $`0<R\le(K+1)/(128n)`$ with $`\delta_{(K+1)/n}(R)`$. The simultaneous sieve replaces this individual norm requirement for the stated primes.

## Consequence at one prescribed radius

Put $`\kappa=1/4096`$ and fix $`0<R\le\min(\lambda/128,\lambda_0/(4\mathrm e))`$. At surviving marks in the second alternative a native bound $`N_\alpha((1+\delta_\lambda(R))R)<\kappa nR`$ suffices for the modular test $`N_x(R)<\kappa nR`$. A modular violation forces at least $`\kappa nR`$ native zeros at the enlarged radius. Conversely a native violation $`N_\alpha((1-\delta_\lambda(R))R)\ge\kappa nR`$ forces a modular violation at $`R`$. The same margins transfer tests with the two marks interchanged. The common threshold here is normalized by the prescribed radius $`R`$ in both comparisons.

Such a violation at order above $`\sqrt p`$ can only arise from a source with $`d\ll nR/\kappa`$ and $`H\ll R/\kappa`$ when $`R/\kappa`$ is sufficiently small. The largest native dissociated rank $`b`$ of the first $`n`$ powers is at least $`d`$ by their power basis, and $`b\gg n\min(1,H)`$ by the native rank estimate. Its asymptotic form gives the finite one since the rank in $`jn`$ positions is at most $`jb`$. The translated-mask and Jensen bound applies on the native character torus as well, giving $`N_\alpha(t)\le4n^2t^2/(b\ln2)`$ for $`t\le1/2`$. Apply it with $`t=(1+\delta_\lambda(R))R`$. The estimate controls where a violation can occur. A uniform bound for all the remaining native sources at one such radius is still open. [Native dissociated rank](periodic-dissociated-powers-and-the-mahler-gap.md#erasing-positions-from-prescribed-supports) · [Translated-mask count (5)](where-the-complex-zeros-of-the-original-binary-return-accumulate.md#finite-bounds-and-the-converse-at-the-original-width)
