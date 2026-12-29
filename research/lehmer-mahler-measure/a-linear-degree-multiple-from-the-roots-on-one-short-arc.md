# A linear-degree multiple from the roots on one short arc

Let $`P\in\mathbb Z[X]`$ have degree $`d\ge1`$, with no zero or root-of-unity roots, and put $`h=\log M(P)`$. Fix $`|\zeta|=1`$ and $`0<r\le1/4`$. Only the roots in the complex disk $`|z-\zeta|<r`$ will need local information. Let $`Q_1,\ldots,Q_s`$ be complex polynomials of degree at most $`E`$, all vanishing on those roots with their multiplicities. On the circle put $`T=\sum_\nu|Q_\nu|^2`$ and let $`\ell(T)`$ denote the sum of absolute Laurent coefficients. Write $`I`$ for the arc of angular radius $`r/64`$ about $`\zeta`$ and use normalized angular measure $`dm`$. If $`T\ne0`$, then for absolute positive constants $`c,C`$,
```math
                 h\ \ge\ \frac{c d}{E+Cd/r}
                   \left(\frac{\int_I T\,dm}{\ell(T)}\right)^2 .
                 \tag{1}
```
There are actual multiples of $`P`$ of degree at most $`E+Cd/r`$ realizing a pooled coefficient-correlation cost at most $`C\ell(T)/\int_I T\,dm`$ when the inner mass is positive. All other roots of $`P`$ may be arbitrarily distributed and arbitrarily close to each other.

For example, if the roots in **one fixed disk** all satisfy a nonzero $`k`$-term relation of degree $`O(d)`$, then $`h`$ has a positive lower bound depending only on the disk radius, $`k`$ and the degree ratio. Exponents and coefficients may vary with the input. Equivalently, for any fixed cover of the circle by such inner arcs, every local bounded-cost pool of linear degree on a sequence $`h\to0`$ loses its normalized mass on its own inner arc. Conversely a global bounded-cost pool necessarily retains positive mass on at least one arc in that cover, since its integrals on the arcs sum to at least its total mass. Thus one local pool retaining mass would supply the global certificate. The existence of such a pool for general small-measure inputs remains open.

## A polynomial that removes exterior roots

By rotation take $`\zeta=1`$. We construct a Laurent polynomial $`W`$ whose exponent width is at most $`Cd/r`$, which vanishes at the prescribed exterior roots with multiplicity and satisfies
```math
         \ell(W)\le C,\qquad \inf_{|\theta|\le r/64}|W(e^{i\theta})|\ge c .
         \tag{2}
```
For the exterior roots $`\alpha`$ write $`x=(z-1)/r`$ and
```math
    U(x)=\prod_{|\alpha-1|\ge r}\left(1+\frac{r}{1-\alpha}x\right).
```
Put $`A(x)`$ equal to the Taylor polynomial of $`1/U`$ at zero through degree $`4d`$, and $`V=UA`$. Each linear coefficient in the product has magnitude at most one. On $`|x|=1/2`$ we have $`|1/U|\le2^d`$. On $`|x|\le1/4`$, the remainder of the Taylor series times $`|U|\le(5/4)^d`$ is at most $`(5/2)^d 2^{-4d}<1/4`$. Consequently on $`|x|\le1/8`$ we have both $`|V|\ge3/4`$ and $`|V|+|V'|\le C`$, the derivative bound by Cauchy's estimate. Also $`\ell(V)\le C_0^d`$ as a polynomial in $`x`$, by the same Taylor coefficient bounds and $`\ell(U)\le2^d`$. It has degree at most $`5d`$, so on the whole plane
```math
             |V(x)|+|V'(x)|\le C_1^d(1+|x|)^{5d}.
             \tag{3}
```

Take a smooth real cutoff $`\psi_r`$ equal to one on $`|\theta|\le r/32`$ and supported on $`|\theta|\le r/16`$, between zero and one with $`|\psi'_r|\le C/r`$. Use circle distance for all angular intervals. Choose $`K=8d`$ and $`L=\lceil L_0/r\rceil`$ for an absolute constant $`L_0`$ to be chosen large. Define
```math
    D_L(\theta)=L^{-1}\sum_{j=0}^{L-1}e^{ij\theta},\qquad
    H(\theta)=|D_L(\theta)|^{2K}\Big/\int |D_L|^{2K}\,dm,\qquad
    \Psi=H*\psi_r .
```
The denominator in $`H`$ is at least $`c/(L\sqrt K)`$. On the interval $`|\theta|\le1/(L\sqrt K)`$, centering the phases in $`D_L`$ and bounding their cosines below gives $`|D_L|\ge1-1/(8K)`$. On $`|\theta|\le\pi`$ we also have $`|D_L(\theta)|\le\min(1,\pi/(L|\theta|))`$. It follows that the mass of $`H`$ outside $`|\theta|\le r/64`$ is less than $`1/2`$ for large absolute $`L_0`$. Indeed integration of the power bound gives at most $`C\sqrt K(Lr)(64\pi/(Lr))^{2K}`$. Thus $`\Psi\ge1/2`$ on $`I`$. Everywhere $`|\Psi|\le1`$ and $`|\Psi'|\le C/r`$ by positivity and convolution.

More precisely for $`r/8\le|\theta|\le\pi`$ the distance to each point of the cutoff support is at least $`|\theta|/2`$. Integrating the kernel bound against $`\psi_r`$ and $`r\psi'_r`$ gives
```math
   |\Psi(\theta)|+r|\Psi'(\theta)|
          \le C\sqrt K (Lr)
                \left(\frac{C_2}{(Lr)(1+|\theta|/r)}\right)^{2K}.
          \tag{4}
```
Here $`C_2`$ is absolute since $`|\theta|/r\ge1/8`$.

Take $`W(e^{i\theta})=V((e^{i\theta}-1)/r)\Psi(\theta)`$. It is a Laurent polynomial with the required zeros and width $`O(d+KL)=O(d/r)`$. For $`|\theta|\le r/8`$ the local bounds for $`V,\Psi`$ apply. For larger $`|\theta|`$, use $`|x|\le|\theta|/r`$ in (3) and (4). Since $`2K=16d`$, increasing $`L_0`$ absorbs $`C_1^d`$ and all prefactors, giving globally
```math
       |W(e^{i\theta})|+
        r|\partial_\theta W(e^{i\theta})|
             \le C(1+|\theta|/r)^{-2}.
```
Hence $`\|W\|_2^2+r^2\|\partial_\theta W\|_2^2\le Cr`$. In coefficient space Cauchy–Schwarz with weights $`1+(kr)^2`$ bounds $`\ell(W)`$ by the square root of this quantity times $`(\sum_{k\in\mathbb Z}(1+(kr)^2)^{-1})^{1/2}\ll r^{-1/2}`$. On $`I`$ the two lower bounds give $`|W|\ge3/8`$, proving (2).

## Keeping the local mass in the full multiple

After a common monomial shift the polynomials $`WQ_\nu`$ are ordinary multiples of $`P`$. Their pooled autocorrelation is $`|W|^2T`$ on the circle. Its coefficient length is at most $`\ell(W)^2\ell(T)`$. Its central coefficient is its integral, at least $`(3/8)^2\int_I T\,dm`$. Apply the coefficient-correlation inequality at the actual degree bound $`E+Cd/r`$ to get (1). Its proof works for complex multiples and for arbitrary reciprocal signatures. [Coefficient-correlation inequality, equation (2)](a-coefficient-correlation-bound-for-every-multiple-of-a-small-measure-factor.md).

For the sparse consequence take one $`k`$-term polynomial $`Q`$ and normalize $`\|Q\|_2=1`$. Then $`\ell(|Q|^2)\le k`$ and $`\sup_{\mathbb T}|Q|\ge1`$. If $`k\ge2`$, apply the measurable-set Turán–Nazarov inequality on an interval of length $`2\pi`$ containing $`I`$ to the subset of $`I`$ where $`|Q|\le a`$. For $`a=(c_1 r)^{k-1}`$ with $`c_1`$ sufficiently small the subset has measure at most half that of $`I`$. Therefore $`\int_I |Q|^2\,dm\ge c r(c_1r)^{2k-2}`$. A single monomial has unit magnitude everywhere. This proves the claimed lower bound uniformly in the frequencies, including when a disk contains no roots. [Nazarov's local bound for exponential polynomials](https://www.mathnet.ru/eng/aa397).

## A sparse relation on an arbitrary fraction of the roots

There is a separate way to dispense with a prescribed disk and exact vanishing. Let $`P`$ be a monic integer unit polynomial as above. Count its complex roots with multiplicity. Let $`s\ge2`$, let $`E\ge d`$ and write $`L=Eh/d`$. For every nonzero complex polynomial $`Q`$ of degree at most $`E`$ with at most $`s`$ terms and every $`0\le t\le1`$,
```math
 \frac1d\#\left\{P(z)=0:
     \frac{|Q(z)|}{\max(1,|z|)^E}\le t\,\ell(Q)\right\}
 \ \le\ C\left(t^{1/(s-1)}+
                         L^{1/(s(s-1)+1)}\right).
 \tag{5}
```
Here the constant is absolute, including as the number of terms grows. The subset, exponents and coefficients may all be chosen after seeing the roots. In particular a nonzero $`s`$-term polynomial of degree at most $`Ad`$ vanishing on any fraction $`\delta>0`$ of the roots forces $`h\ge (\delta/C)^{s(s-1)+1}/A`$ for $`A\ge1`$. This also applies to inputs with leading or constant coefficient of magnitude at least two by their absolute gap. For exact vanishing the new condition needs no spacing and no localization of the selected roots. It remains to produce a relation capturing such a fraction in the unrestricted case.

Normalize $`\ell(Q)=1`$ and put $`b=s-1`$. On the unit circle $`|Q|\le1`$ and $`\sup|Q|\ge\|Q\|_2\ge s^{-1/2}`$. The same measurable-set Turán–Nazarov inequality used above gives, for normalized circle measure,
```math
                  m\{|Q|\le y\}\le C y^{1/b},\qquad 0\le y\le1 .
 \tag{6}
```
The Turán–Nazarov constant inside the base of its power is absolute. Taking the root of the inequality costs only $`s^{1/(2b)}\le\sqrt2`$ from the lower bound on the supremum. If there are fewer terms the same bound follows by weakening the exponent, and a monomial satisfies it directly.

Write $`u=z/|z|`$ and let $`\mu`$ be the empirical probability measure of the angular projections of all roots. For every integer $`K\ge1`$ we have
```math
         \max_{1\le |j|\le KE}|\widehat\mu(j)|
                \le C(\sqrt{KL}+KL).
 \tag{7}
```
This is the [angular moment bound for powers of the actual conjugates](a-coefficient-correlation-bound-for-every-multiple-of-a-small-measure-factor.md#one-angular-coefficient-at-the-degree-of-the-actual-power). The condition $`E\ge d`$ absorbs the degree error even for powers that generate smaller fields.

For any integer $`K\ge2`$ put $`\phi=2\arcsin |Q(u)|`$. Use the Fejér polynomial normalized to have peak one,
```math
 F_K(u)=\left|K^{-1}\sum_{j=0}^{K-1}e^{ij\phi}\right|^2
       \le \min\left(1,\frac{1}{K^2|Q(u)|^2}\right).
```
It is at least an absolute positive constant when $`|Q(u)|\le 1/(8K)`$, by bounding the real parts of the summands there. Its integral is $`O(K^{-1/b})`$ by (6), splitting at $`1/K`$ and then into intervals with endpoints $`2^j/K`$. The resulting geometric series has ratio at most $`1/2`$ for every $`b\ge1`$. Its squared integral norm satisfies the same bound because $`0\le F_K\le1`$.

The Fejér polynomial is even in $`\phi`$. It is therefore a polynomial of degree at most $`K-1`$ in $`\cos\phi=1-2|Q(u)|^2`$. Every Fourier frequency in it is a sum of at most $`K-1`$ differences of the exponents of $`Q`$. Subtract one reference exponent from all exponents. The other at most $`b`$ exponents have integer weights between $`-K`$ and $`K`$ in each such sum. Consequently there are at most $`(2K+1)^b`$ distinct frequencies, all of magnitude at most $`KE`$. Parseval and Cauchy–Schwarz now give $`\ell(F_K)\le C\,3^{b/2}K^{b/2-1/(2b)}`$. Comparison of its angular integral with its empirical mean using (7) gives
```math
 \mu\{|Q(u)|\le 1/(8K)\}
 \le C\left(K^{-1/b}+
       3^{b/2}K^{b/2-1/(2b)}(\sqrt{KL}+KL)\right).
 \tag{8}
```

For the original complex roots, the difference between $`Q(u)`$ and $`Q(z)/\max(1,|z|)^E`$ is bounded by $`E|\log |z||`$, term by term. Since $`\sum_z|\log|z||=2h`$, the fraction where this difference exceeds $`1/(16K)`$ is at most $`32KL`$. Thus (8) bounds the left side of (5) for $`t\le1/(16K)`$ after adding $`32KL`$. Take $`K`$ to be the integer part of
```math
          \min\left\{(16t)^{-1},\, (3^b L)^{-b/(b(b+1)+1)}\right\}
```
with the first term infinite at $`t=0`$. If the integer part is less than two, the right side of (5) with an absolute constant already bounds one. Otherwise $`KL\le1`$ and $`3^b L K^{b+1+1/b}\le1`$. Both error terms in (8) and the radial error are then $`O(K^{-1/b})`$. Taking the inverse $`b`$-th power in the cutoff costs at most an absolute factor since $`3^{b/(b(b+1)+1)}\le3`$. This proves (5) uniformly in $`s`$.

For the corresponding spectral statement take any subset $`S`$ of at least $`\delta d`$ roots, with their row indices, and any choice $`J`$ of $`s`$ distinct exponents in $`[0,E]`$. Form the matrix
```math
             A_{z,j}=\frac{z^j}{\sqrt d\,\max(1,|z|)^E},
                     \qquad z\in S,\quad j\in J .
```
If $`L\le(\delta/(4C))^{s(s-1)+1}`$, every eigenvalue of $`A^*A`$ is at least $`(\delta/2)(\delta/(4C))^{2(s-1)}`$. Indeed choose $`t=(\delta/(4C))^{s-1}`$ in (5) so that at most $`\delta d/2`$ rows in the entire input lie below the threshold. Apply the result to each unit coefficient vector on $`J`$, whose coefficient length is at least one. At least $`\delta d/2`$ retained rows have squared unnormalized sample above $`t^2`$. This proves the eigenvalue bound simultaneously for every row deletion of the stated size. For fixed $`\delta`$ the bound therefore holds for any $`s\le c_\delta\sqrt{\log(1/L)}`$ when $`L`$ is small. It permits a growing number of freely chosen columns even after all but a fixed positive fraction of the root rows are erased. The full matrix in dimension proportional to $`d`$ remains uncontrolled.
