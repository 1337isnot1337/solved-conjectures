# A phase at the origin detects nontrivial double roots

Let $`n=\lceil\log_2p\rceil`$ for an odd prime $`p`$, and take all multipliers $`x\in\mathcal H_p`$ of order greater than $`\sqrt p`$. Assume $`p`$ sufficiently large that $`n<\sqrt p`$. For independent fair bits let $`W(T)=\sum_{i=0}^{n-1}(B_i-B_i')T^i`$. Write $`B_p`$ for the probability that $`W`$ is nonzero and has a double root in $`\mathcal H_p`$. Its expected number of distinct such roots is $`C_p`$, with $`B_p\le C_p\le (n-1)B_p/2`$. The fixed-power upper estimate on either quantity on a density-one set of primes is equivalent to Lehmer's conjecture. [Original-prime double-root criterion](what-a-double-root-in-the-original-prime-cycle-says-about-binary-growth.md)

There is a lossless phase experiment for this event. Propagate the value and derivative of a word together on $`\mathbb F_p^2`$ by the step
```math
 (v,w)\longmapsto(xv+d,v+xw),\qquad d=B-B'.
```
Write $`D_x`$ for its transition matrix on columns. At each arrival at $`(0,0)`$ multiply the amplitude by $`\omega`$, with $`|\omega|=1`$, obtaining $`D_{x,\omega}=[I+(\omega-1)P_0]D_x`$. For the single phase $`\omega_n=e^{2\pi i/n}`$ the relative trace satisfies
```math
 (1-\cos(2\pi/n))C_p\ \le
 \sum_{x\in\mathcal H_p}\left[1-\mathrm{Re}\,\mathrm{Tr}(D_{x,\omega_n}^{\,n})\right]
 \ \le\ 2n C_p .                                                        \tag{1}
```

An Abel average over phases yields a sharper measurement $`J_p`$. It is the fraction of the counted returns, weighted by the fraction of time each returning path spends away from the observed vertex, times $`C_p`$. For absolute constants and $`C_p>0`$,
```math
 \frac{C_p}{n}\le J_p\le C_p,\qquad
 0\le 1-\frac{J_p}{C_p}
 \le \frac{C}{n}\left[\ln(2n)+\ln^+(1/C_p)\right].                      \tag{2}
```
Consequently $`J_p/C_p\to1`$ on every sequence with $`\ln^+(1/C_p)=o(n)`$. When $`C_p=0`$ the measured signal is exactly zero. Thus on the sequences relevant to failure of a fixed power saving, even the leading total mass of nontrivial marked returns survives this scattering measurement. A single phase also recovers the full leading mass. At $`\omega=e^{i\pi/n}`$ the imaginary part of the trace gives this stronger relative estimate in (8) below.

## A scalar scattering determinant and the phase of a closed path

For each $`x`$ let $`u_j(x)=(D_x^j)_{00}`$. Horner evaluation shows this is the probability that both the value and the derivative vanish for a length-$`j`$ difference word, including an identically zero word. Put $`F_x(z)=\sum_{j\ge1}f_j(x)z^j`$, where $`f_j(x)`$ is the first positive return law from zero. If zero is the exterior port and the other states form the interior matrix $`K`$, writing $`D_x`$ in block rows $`(d_0,b)`$ and $`(c,K)`$ gives $`F_x(z)=z[d_0+zb(I-zK)^{-1}c]`$. Feeding back the port with phase $`\omega`$ gives the relative characteristic determinant
```math
 \Delta_{x,\omega}(z)=\frac{\det(I-zD_{x,\omega})}{\det(I-zD_x)}
                     =\frac{1-\omega F_x(z)}{1-F_x(z)}.                 \tag{3}
```
This follows by eliminating the interior block. For $`0<a<1`$ the physical frequency integral is
```math
 \frac{2n}{a^n}\int_0^{2\pi}\cos(n\theta)
             \ln|\Delta_{x,\omega}(ae^{i\theta})|\,\frac{d\theta}{2\pi}
 =\mathrm{Re}\left[\mathrm{Tr}(D_x^n)-\mathrm{Tr}(D_{x,\omega}^n)\right]. \tag{4}
```
Indeed the analytic logarithm vanishing at zero has $`j`$th Taylor coefficient equal to the relative trace divided by $`j`$. Both matrices are contractions, since the untagged transition is a convex combination of permutations. The integral has the same Abel limit as $`a\uparrow1`$. At fixed prime the boundary logarithms are integrable, also when a determinant has a unit-circle zero, by factoring the two polynomials. Equations (3) and (4) put the measurement in the relative determinant of a physical return port. For the resonance interpretation of trace identities and the fractal Weyl upper bound for open quantum baker maps see [Dyatlov and Zworski, *Mathematical Theory of Scattering Resonances*](https://math.mit.edu/~dyatlov/res/res_final.pdf) and [Dyatlov and Jin, *Resonances for open quantum maps and a fractal uncertainty principle*](https://arxiv.org/abs/1608.02238).

A length-$`n`$ difference word acts by an affine map whose linear part is the $`n`$th power of the step matrix. Its eigenvalues are both $`x^n\ne1`$. Each word therefore has exactly one cyclically closed start, and $`\mathrm{Tr}(D_x^n)=1`$. Write $`L_x`$ for the number of visits to the origin among the $`n`$ positions on this closed path, counting the endpoints cyclically. Then $`\mathrm{Tr}(D_{x,\omega}^n)=\mathbb E\,\omega^{L_x}`$. The all-zero word has $`L_x=n`$. A nonzero word that visits the origin has $`1\le L_x\le n-1`$. All these visit counts have $`1-\mathrm{Re}(\omega_n^{L_x})\ge1-\cos(2\pi/n)`$. Rotation preserves the word law, so the chance that the nonzero closed path visits zero at least once is between the probability of a nonzero rooted return and $`n`$ times this probability. Summing proves (1). Reversing the independent list of coefficients between Horner order and the definition of $`W`$ preserves the joint law over all marks.

## The Abel average and its positive terms

For $`s>0`$ put $`r=e^{-s/n}`$. Average over $`\omega_k=e^{2\pi ik/n}`$ with weights proportional to the Poisson kernel $`P_r(2\pi k/n)=(1-r^2)/|1-r\omega_k|^2`$, for $`0\le k<n`$. Denote this probability average by $`\mathbb E_r`$. Define
```math
 J_p=\lim_{s\downarrow0}\frac{2}{s^2}
    \sum_{x\in\mathcal H_p}\mathbb E_r
                  \left[1-\mathrm{Re}\,\mathrm{Tr}(D_{x,\omega_k}^{\,n})\right].
                                                                         \tag{5}
```
For an integer $`0\le L\le n`$, grouping the Poisson series by its residue class modulo $`n`$ gives
```math
 \begin{aligned}
 1-\mathbb E_r\,\mathrm{Re}(\omega_k^L)
 &=\frac{(1-r^L)(1-r^{n-L})}{1+r^n}
 \\&=\frac{2\sinh(sL/(2n))\sinh(s(n-L)/(2n))}{\cosh(s/2)} .
 \end{aligned}
```
After multiplication by $`2/s^2`$ the weight is $`(L/n)(1-L/n)(1+O(s^2))`$, uniformly in both $`n,L`$ for $`0<s\le1`$. Both endpoints vanish identically. The relative error remains uniform in the prime after summing because every term is positive. In particular (5) equals $`\sum_x\mathbb E[(L_x/n)(1-L_x/n)]`$. Cyclic reindexing of the marked visit gives the equivalent expression on paths started at zero,
```math
 J_p=\sum_x \mathbb E_0\!\left[
     \mathbf{1}_{\{\text{nonzero word returning at }n\}}(1-L_x/n)\right]
   =\frac1n\sum_{x\in\mathcal H_p}\sum_{j=1}^{n-1}
                [u_n(x)-u_j(x)u_{n-j}(x)].                              \tag{6}
```
For the last identity, split a rooted return at time $`j`$. The probability that it visits zero there is $`u_j(x)u_{n-j}(x)`$ by independence. Every bracket in (6) is nonnegative, and the identically zero word cancels inside each bracket. A nonzero word returning at time $`n`$ spends at least one time position away from zero, proving the first bounds in (2).

## Uniform control of repeated visits across all multipliers

Take $`a=e^{-1/n}`$ and $`U_x(a)=\sum_{j\ge0}u_j(x)a^j`$. There is an absolute bound $`U_x(a)\le C_0`$ for the admissible marks. Indeed the value coordinate alone bounds $`u_j(x)\le 1/p+C_1 j^{-3/2}`$ for $`1\le j\le\lfloor\sqrt p/2\rfloor`$ by the distinct-power Fourier estimate. Beyond this range the trivial probability bound contributes $`O(n e^{-\sqrt p/(2n)})`$. Renewal now gives $`F_x(a)=1-1/U_x(a)\le\vartheta<1`$ uniformly. A path from zero that returns at least $`k`$ times by time $`n`$ has probability at most $`a^{-n}F_x(a)^k\le e\vartheta^k`$. [Distinct-power return estimate](what-the-leading-eigenvalue-remembers-after-deleting-one-affine-state.md#a-uniform-tail-for-the-return-probabilities)

The same return estimate can be pooled over all multipliers at a polynomial cost in the word length. For each cyclic nonzero word with $`L_x\ge k\ge1`$ choose an excursion from zero to zero containing a nonzero digit. Such an excursion exists since the excursions partition the closed path. There are at most $`n^2`$ possible oriented starting positions and lengths. Reveal the digits on that interval. A nonzero revealed word can return from zero only at a root of its nonzero value polynomial. This leaves at most $`n-1`$ candidate multipliers, chosen independently of the remaining digits. For each candidate the complementary interval must return from zero at least $`k-1`$ times by time $`n`$. It follows that
```math
 \sum_{x\in\mathcal H_p}\Pr(W\ne0,\ L_x\ge k)\le e n^3\vartheta^{k-1}. \tag{7}
```
The bound includes an excursion using the entire word. This estimate has no factor $`p`$ from the number of possible multipliers.

The difference $`C_p-J_p`$ is the rooted nonzero return mass weighted by $`L_x/n`$. Through $`L_x<k`$ it costs at most $`(k/n)C_p`$. On the complement it is bounded by (7), since any rooted return provides the unique closed start. Choose $`k`$ of size $`1+C_2(\ln(2n)+\ln^+(1/C_p))`$ so the tail is at most $`C_p/n`$. If $`k>n`$ the relative estimate already follows from $`J_p\ge0`$. This proves (2).

## A single physical phase and an outer annulus

Set $`\omega=e^{i\pi/n}`$ and define $`X_p=\pi^{-1}\sum_{x\in\mathcal H_p}\mathrm{Im}\,\mathrm{Tr}(D_{x,\omega}^{\,n})`$. This time the path weight is $`\sin(\pi L_x/n)/\pi`$. It is strictly positive for $`0<L_x<n`$ and vanishes at both endpoints. Equivalently, in (4) replace the cosine by the sine. The resulting integral times $`2n/a^n`$, with the integral normalized by $`d\theta/(2\pi)`$, gives $`\mathrm{Im}\,\mathrm{Tr}(D_{x,\omega}^{\,n})`$. The sign follows from $`\mathrm{Re}[b e^{in\theta}]=\mathrm{Re}(b)\cos(n\theta)-\mathrm{Im}(b)\sin(n\theta)`$ for a complex coefficient $`b`$.

At every such prime the measurement satisfies
```math
 \frac{2}{\pi}J_p\le X_p\le C_p,\qquad
 0\le 1-\frac{X_p}{C_p}\le
 C\left(\frac{\ln(2n)+\ln^+(1/C_p)}{n}\right)^2
 \quad(C_p>0).                                                         \tag{8}
```
Indeed $`\sin(\pi b)\ge2\min(b,1-b)\ge2b(1-b)`$ for $`0\le b\le1`$. Re-rooting as in (6) represents $`X_p`$ as the sum over nonzero rooted returns weighted by $`\sin(\pi b)/(\pi b)`$ for $`b=L_x/n`$. This factor is at most one and differs from one by at most $`C b^2`$. Cut at $`k`$ as in (7), increasing the constant to make the remaining tail at most $`C_p/n^2`$. This proves (8). At fixed $`s>0`$ the Poisson measurement in (5), before multiplication by $`2/s^2`$, likewise equals $`(s\tanh(s/2)+o(1))C_p`$ whenever $`\ln^+(1/C_p)=o(n)`$. Its weight divided by $`s\tanh(s/2)b`$ extends smoothly to value one at $`b=0`$ and is bounded on $`[0,1]`$. Apply (7) again.

For an annular formulation, keep the eigenvalues of the phase-tagged matrices with $`|\lambda|>1/16`$ and count algebraic multiplicities. There are fewer than $`p^3`$ eigenvalues altogether, and $`p^3(1/16)^n\le p^{-1}`$. Hence
```math
 \left|X_p-\frac1\pi
       \sum_{x\in\mathcal H_p}
       \sum_{\substack{\lambda\in\mathrm{Spec}(D_{x,\omega})\\|\lambda|>1/16}}
                       \mathrm{Im}(\lambda^n)\right|\le\frac{1}{\pi p}.  \tag{9}
```
In particular (9) measures the same leading mass on every subexponential sequence. The positivity argument is on closed paths. Individual resonance terms in the annulus can have either sign.

At $`p=31`$ the first binary width is five. Both $`11`$ and $`3`$ are primitive roots. At $`x=11`$ the polynomial $`T^3-T^2-1`$ and its derivative vanish. Counting the two independent binary endpoints gives $`4^j u_j(11)=1,2,4,8,20,52`$ for $`0\le j\le5`$. Enumerating the closed starts gives
```math
 \mathbb E\,z^{L_{11}}=(932+20z+40z^2+32z^5)/1024,\qquad
 \mathbb E\,z^{L_3}=(992+32z^5)/1024 .
```
Both methods give contributions $`1/80`$ and zero, respectively, to $`J_p`$. Summing all 22 admissible marks gives $`J_{31}=1/20`$.

The annular theorem of Dyatlov and Jin uses the geometry of the trapped sets of the open baker map to obtain a resonance estimate. In this finite affine system (6) and (8) express the required bound through two independent word blocks and one physical scattering phase. A uniform estimate $`X_p\le p^{-\eta}`$ for some fixed $`\eta>0`$ on a density-one set of primes remains open.
