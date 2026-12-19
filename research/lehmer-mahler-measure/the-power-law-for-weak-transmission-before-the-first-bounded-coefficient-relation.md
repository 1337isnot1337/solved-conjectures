# The power law for weak transmission before the first bounded-coefficient relation

Let $`p`$ be an odd prime and let the order of $`x`$ in the multiplicative group exceed $`\sqrt p`$. Delete zero from the fair binary difference walk and use its unitary completion with all loss ports. At $`a=128/129`$ let $`N_x(t)`$ count the eigenvalues of $`S_x(a)^*S_x(a)`$ at most $`t`$, with multiplicities. For a fixed positive integer $`k`$, write $`L_k(x)`$ for the least degree of a nonzero integer polynomial with coefficients in $`[-k,k]`$ that vanishes at $`x`$ modulo $`p`$. We take $`p>k`$. The counting threshold below can move with the prime. [Scattering matrix and port convention](counting-weak-transmission-channels-at-one-fixed-abel-attenuation.md)

Suppose $`h\to\infty`$ and $`h=o(L_k(x))`$ for each fixed $`k`$. Then
```math
 \frac{1}{h}\ln\frac{N_x(e^{-2h})}{p}\ \longrightarrow\ -\kappa,
 \qquad
 a^{-\kappa}\frac{\Gamma(\kappa+1/2)}{\sqrt\pi\,\Gamma(\kappa+1)}=1,
 \qquad \kappa>0.                                                       \tag{1}
```
The root is approximately $`468.71844`$. This is a count of squared singular values at one physical attenuation. The factor two in the threshold converts amplitude into intensity.

At the original width $`n=\lceil\log_2 p\rceil`$ write $`u_n`$ for the probability that two independent binary sums agree. On every sequence with $`-\ln u_n=o(\ln p)`$, all the lengths $`L_k(x)`$ tend to infinity. Consequently (1) holds on that sequence for an unbounded range of depths growing sufficiently slowly. Fast multipliers with $`u_n\le p^{-1/2}`$ have the same law at those depths, and can be chosen at the same primes. A power saving for the original sumset needs information at depth comparable to $`\ln p`$.

## Products on a consecutive stretch

In Fourier coordinates the closed transition $`D`$ is a weighted permutation. Read a cycle in its direction of motion. Its consecutive edge weights, sampled from a uniform starting frequency, are $`w_i=\cos^2(\pi l x^{-i}/p)`$, up to a common shift of the indices. Include the singleton frequency zero for normalized traces. Write $`Z_i=\ln(w_i/a)`$ and $`V_j=\sum_{i=1}^j Z_i`$. For $`U`$ uniform on $`[0,1]`$, set
```math
 \Lambda(t)=\ln\mathbb E[(\cos^2(\pi U)/a)^t]
 =-t\ln a+\ln\frac{\Gamma(t+1/2)}{\sqrt\pi\,\Gamma(t+1)}
 \qquad (t\ge0).
```
It is strictly convex, with $`\Lambda(0)=0`$, $`\Lambda(1)<0`$ and $`\Lambda(t)/t\to-\ln a>0`$. Thus the root in (1) is unique and $`v=\Lambda'(\kappa)>0`$.

For any fixed finite list of positive exponents $`t_b`$ on successive blocks of lengths $`m_b=O(h)`$,
```math
 \ln \mathbb E_l\prod_b\prod_{i\text{ in block }b}(w_i/a)^{t_b}
       = \sum_b m_b\Lambda(t_b)+o(h).                                   \tag{2}
```
Indeed any product of trigonometric polynomials of coordinate degree at most $`k`$ on at most $`L_k(x)`$ consecutive sites has field mean equal to its independent circle mean. A surviving nonconstant Fourier term, after reversing the exponents, would be a forbidden polynomial of degree below $`L_k(x)`$. For fixed $`t>0`$, bound $`(w/a)^t`$ from both sides by nonnegative polynomials in $`w`$ with integrals arbitrarily close to its integral. For a minorant, choose an integer $`b\ge t`$, use $`w^b(w+\eta)^{t-b}\le w^t`$, and approximate the second factor uniformly from below by a positive polynomial. For a majorant use uniform polynomial approximation from above. The fixed degrees eventually fit, and the resulting error in the logarithm per site can be made arbitrarily small. This proves (2). Also $`L_1(x)\le n`$ by the pigeonhole principle, so $`h=o(\ln p)`$.

## An upper count using a finite inverse

Let $`T=aI-D`$ and $`C_x(s)`$ count its singular values at most $`s`$. For $`1<t<\kappa`$ choose a nonnegative polynomial majorant for $`(w/a)^t`$ whose circle mean is $`\rho<1`$. If the majorant has degree $`k`$ and $`m\le L_k(x)`$, normalized Schatten norms satisfy
```math
 \|(D/a)^j\|_{t,p}^t\le\rho^j\quad(1\le j\le m),\qquad
 \|G_m\|_{t,p}\le a^{-1}(1-\rho^{1/t})^{-1},
 \qquad G_m=a^{-1}\sum_{j=0}^{m-1}(D/a)^j .
```
Here the trace is divided by $`p`$. The first bound uses the exact average of the consecutive majorants, since the permutation preserves orthogonality. The second uses the Schatten triangle inequality. The identity $`G_mT=I-(D/a)^m`$ gives the finite bound
```math
  C_x(s)/p\le
       \left(\frac{2s}{a(1-\rho^{1/t})}\right)^t+4^t\rho^m.            \tag{3}
```
To see this, on the low singular subspace of $`T`$ exclude the right singular directions where $`(D/a)^m`$ exceeds $`1/4`$. Require also that $`Tf`$ be orthogonal to the right singular directions where $`G_m`$ exceeds $`1/(2s)`$. The stated Schatten bounds and Markov's inequality control the combined codimension by the right side times $`p`$. A remaining unit vector would give both $`\|G_mTf\|\le1/2`$ and $`\|G_mTf\|\ge3/4`$. Take $`s=e^{-h}`$ and $`m=\lceil C_t h\rceil`$ with $`C_t`$ large enough to make $`\rho^m\le e^{-th}`$. Letting $`t\uparrow\kappa`$ gives the upper count in (1) for the amplitudes of $`T`$.

## Matching trial vectors

Fix $`0<\eta<1/4`$, take $`m=\lceil(1+\eta)h/v\rceil`$ and tilt the uniform law of the starting frequency by $`e^{\kappa V_m}`$. By (2) the log of the normalizing factor is $`o(h)`$. Under the tilted law,
```math
 \Pr\{(1+\eta/2)h\le V_m\le(1+2\eta)h\}\longrightarrow1 .
```
Indeed Chernoff's inequality using (2) at $`\kappa\pm u`$, for sufficiently small fixed $`u>0`$, gives exponential decay on each side by differentiability at $`\kappa`$. Put $`j=\lceil C h\rceil`$. The tilted exponential moment of $`V_{m+j}-V_m`$ is $`\exp(j\Lambda(1)+o(h))`$, by the two-block version of (2). Since $`\Lambda(1)<0`$, choose $`C`$ large enough to have $`V_{m+j}-V_m\le-(1+2\eta)h`$ with probability tending to one. On this joint event $`V_{m+j}\le0`$. Reversing the tilt shows it has uniform probability at least $`\exp(-\kappa(1+2\eta)h-o(h))`$.

Zero cannot satisfy the last descent. At each counted nonzero starting frequency use coefficients $`e^{V_i}`$ on its next $`m+j`$ sites, $`0\le i<m+j`$, with $`V_0=0`$. Under $`T`$ the interior cancels. The two endpoint residuals have absolute values $`a`$ and $`ae^{V_{m+j}}`$, whereas the norm of the vector is at least $`e^{(1+\eta/2)h}`$. Each selected interval meets at most $`2(m+j)+1`$ other possible starts when both output endpoints are included. The order assumption ensures these are genuine cyclic intervals at all sufficiently large primes. A disjoint selection therefore loses a factor $`O(h)`$ in the count, and its whole span has norm ratio at most $`e^{-h}`$ eventually. Min–max and then $`\eta\downarrow0`$ give the matching lower count for $`T`$. This is the rise-and-return trial-vector argument for the affine cycles with the probability of the rise evaluated at its tilted mean. [Excursions and singular values](how-completed-excursions-count-small-singular-values-of-the-affine-walk.md)

## Returning to the physical matrix and to the binary sums

Let $`K`$ denote the zero-punctured transition. Its zero extension differs from $`D`$ in rank at most two. Consequently the threshold counts for $`aI-K`$ and $`T`$ differ by at most three. The physical singular values are those of $`(aI-K)(I-aK)^{-1}`$ with two additional ones. The norm bounds $`\|I-aK\|\le1+a`$ and $`\|(I-aK)^{-1}\|\le1/(1-a)`$ sandwich the physical amplitude count between the counts for $`T`$ at $`(1-a)e^{-h}`$ and $`(1+a)e^{-h}`$, up to three. These constant factors shift $`h`$ by $`O(1)`$. The counts established above grow as $`p\exp[-(\kappa+o(1))h]`$, so bounded rank errors disappear. This proves (1). [Physical singular-value formula](counting-weak-transmission-channels-at-one-fixed-abel-attenuation.md#the-passive-scattering-matrix-and-the-exterior-resolvent)

If some $`L_k`$ stayed bounded along a subsequence, a fixed nonzero integer polynomial would vanish at all the marked residues after extraction. Away from finitely many primes a fixed irreducible factor $`P`$ would vanish there. Its complex root $`\alpha`$ is nonzero and nontorsion by the growing orders. Some absolute value has $`|\alpha|\ne1`$ by Kronecker's theorem. A fixed stride then has dissociated powers in characteristic zero, by dominance of the largest term in that absolute value (read backwards when $`|\alpha|<1`$). Binary differences $`F`$ on the first $`J=\lfloor c_P\ln p\rfloor`$ sites transfer faithfully for small fixed $`c_P>0`$: every nonzero resultant has absolute value at most $`J^{\deg P}M(P)^J<p`$. Choose $`c_P`$ also so that $`J\le n`$. Conditioning on the other bits thus bounds the largest modular atom by $`2^{-c'_P\ln p}`$, contradicting $`-\ln u_n=o(\ln p)`$. This proves the assertion about all $`L_k`$.

There is an explicit range in terms of the observed collision. Set $`\theta=-\ln u_n/n\to0`$. For some absolute $`c>0`$, (1) holds throughout every sequence of depths
```math
       h\to\infty,\qquad h\le
       \exp[c\,\theta^{-1/3}\ln(2/\theta)].                              \tag{4}
```
Indeed the inverse at the observed atom supplies a marked nontorsion unit polynomial $`P`$ with $`d=\deg P\ll\theta\ln p`$ and $`H=\ln M(P)\ll\theta`$. The largest atom is at least $`u_n`$, and the order excludes the cyclotomic case. Dobrowolski's degree bound gives $`\ln d\gg\theta^{-1/3}\ln(2/\theta)`$. Choose $`c`$ so small that the square of the upper endpoint in (4) is below $`d`$. For each fixed $`k`$, let $`J`$ be the integer part of that square. A nonzero polynomial of degree at most $`J`$ and coefficient height at most $`k`$ has nonzero resultant with $`P`$ since $`J<d`$. Its log absolute resultant is at most $`d\ln(k(J+1))+JH=o(\ln p)`$, using $`d\ll\theta\ln p`$, $`\ln J\ll\theta^{-1/3}\ln(2/\theta)`$ and $`J<d`$. Such a polynomial cannot vanish at the marked residue. Thus $`L_k(x)>J`$ for all large primes, which implies the hypothesis of (1) across (4). [Inverse at the observed atom](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom) · [Dobrowolski's degree bound](https://doi.org/10.4064/aa-34-4-391-401)

Conversely, for any prescribed $`h\to\infty`$ with $`h=o(\ln p)`$, one can select fast marks satisfying the hypotheses of (1) at each large prime. Choose integers $`k,R\to\infty`$ sufficiently slowly that $`R h\ln(2k+1)=o(\ln p)`$. The union of roots of the nonzero tests of degree at most $`\lceil Rh\rceil`$ and height at most $`k`$ has size $`p^{o(1)}`$ by the polynomial root bound. Summing $`u_n`$ over all multipliers costs at most $`n+1`$ by the same bound applied to binary differences. This excludes $`O(n\sqrt p)`$ more marks with $`u_n>p^{-1/2}`$. Multiplicative order at most $`\sqrt p`$ costs at most $`\sqrt p\,\tau(p-1)=p^{1/2+o(1)}`$ marks. The remaining marks give the claimed comparison. At the required threshold $`h=\ln p`$, (3) would need extra arithmetic information about products extending beyond the range of the independent-coordinate tests.

## Annuli and the order of Abel regularization

For every fixed $`b>1`$, the interval $`e^{-2bh}<\lambda\le e^{-2h}`$ contains $`p\exp[-(\kappa+o(1))h]`$ transmission eigenvalues in the range of (1). Indeed (1) applies at both depths and the deeper count is exponentially smaller. For real $`M>0`$, put $`A_x=S_x(a)^*S_x(a)`$ and use the positive regularized trace
```math
 R_M(y)=\frac1p\mathrm{Tr}(I+A_x/y)^{-M}
       =\int_0^\infty \frac{N_x(yu)}p\,\frac{M\,du}{(1+u)^{M+1}} .
```
The equality follows by integrating separately for each eigenvalue. With $`\beta=1/(1+y)`$ the kernel also equals $`(1-\beta)^M(I-\beta(I-A_x))^{-M}`$, whose binomial series converges with positive operator terms. At a moving threshold as in (1),
```math
    \frac{\ln R_M(e^{-2h})}{h}\ \longrightarrow\ -\min(2M,\kappa).     \tag{5}
```
For the upper bound fix $`1<t<\kappa`$ and use the same $`m=\lceil C_th\rceil`$ in (3) for all amplitude thresholds. The physical comparison and $`h=o(\ln p)`$ give $`N_x(z)/p\ll_t z^{t/2}+e^{-th}`$, also bounded by $`1+1/p`$. Split the integral at $`u=e^{2h}`$. The power of $`u`$ on the first part yields decay $`\exp[-\min(2M,t)h]`$ up to a factor $`O_{M,t}(1+h)`$, and the tail is $`O_M(e^{-2Mh})`$. For the lower bound the channels below $`e^{-2h}`$ each contribute at least $`2^{-M}`$, and passivity gives $`R_M(y)\ge(y/(1+y))^M`$ from the whole spectrum. Let $`t`$ increase to $`\kappa`$. In particular the order-one Abel trace has exponent two throughout this range. Resolvent powers above $`\kappa/2`$ recover the channel-count exponent itself.

## The mean count at the original cutoff

At the full depth $`h=\ln p`$ one can still bound the mean channel count at every prime, now including multipliers of every order. With $`\lambda=\log_2(129/128)<0.01123`$ one has
```math
 \frac1{p-1}\sum_{x\ne0}N_x(p^{-2})\ll (\ln p)\,p^\lambda .             \tag{6}
```
In fact use the codimension argument of (3) with the normalized trace norm at $`t=1`$, before replacing the two norms by geometric bounds. At each $`x`$ the norm $`\|(D/a)^j\|_{1,p}`$ is exactly $`a^{-j}u_j(x)`$, by averaging the weight product over the starting frequency. For two independent binary words the identical pair has probability $`2^{-j}`$ and each nonidentical difference has at most $`j-1`$ roots. Averaging over multipliers therefore gives
```math
 \mathbb E_x\|(D/a)^j\|_{1,p}
       \le (2a)^{-j}+\frac{j a^{-j}}{p-1}\qquad(j\ge1).
```
Take $`m=n`$. Summing this inequality over $`0\le j<m`$, with the identity at $`j=0`$, bounds $`\mathbb E_x\|G_m\|_{1,p}`$ by an absolute constant. At $`j=m`$ the right side is $`O(n p^{-1+\lambda})`$. The codimension bound gives $`\mathbb E_x C_x(s)/p\le 2s\mathbb E_x\|G_m\|_{1,p}+4\mathbb E_x\|(D/a)^m\|_{1,p}`$. Use $`s=(1+a)/p`$ and the bounded rank error to obtain (6). The mean bound permits rare individual multipliers with many more channels.
