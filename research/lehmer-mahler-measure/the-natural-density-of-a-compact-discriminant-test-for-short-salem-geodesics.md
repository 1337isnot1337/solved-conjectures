# How often compact Salem rotations meet the power-discriminant bound

Let $`\lambda=e^h`$ be a Salem number of degree $`2(s+1)`$, with compact conjugate pairs represented by angles $`\theta_1,\ldots,\theta_s`$. At a dilation $`u\ge1`$ define the observable using only those compact conjugates,
```math
 B_K(u)=\frac1{Ks}\sum_{m=1}^K\sum_{i\lt j}
       \log|2\cos(mu\theta_i)-2\cos(mu\theta_j)|.
```
For any fixed such number with $`s\ge e^{12K}`$, the upper natural density of integers $`u`$ for which $`B_K(u)\ge1/2`$ is at most $`C e^{-cK}`$ for absolute $`c,C>0`$. On the other hand, along **any** sequence of Salem numbers tending to one, all integers
```math
                        1\le u\le \frac1{4Kh}
```
meet that threshold for all sufficiently large degrees, uniformly in $`K`$. In particular, taking $`K=\lfloor h^{-1/3}\rfloor`$, an initial block of order $`h^{-2/3}`$ must consist entirely of hits to a set of natural upper density $`O(e^{-c h^{-1/3}})`$. These are dilations of the actual compact rotation of each individual number. The early-time assertion uses its integral trace orders. The density assertion uses the long-time distribution of that same rotation. A density at infinite time does not by itself bound the length of the initial block.

## Arithmetic at all early dilations

Let $`n=s+1`$ and $`Q`$ be the minimal polynomial of $`\lambda+\lambda^{-1}`$. All its roots are real. Put $`d_Q=\log|\mathop{\mathrm{disc}} Q|/(2s)`$. The trace of the $`b`$-th power is an integral polynomial in the initial trace and still has degree $`n`$. Indeed, power collisions would identify two Salem conjugates up to a root of unity, which is impossible upon taking either of them to the unique root of modulus greater than one. Inverse-pair collisions are excluded the same way. The discriminant of that trace order is an integer square multiple of $`|\mathop{\mathrm{disc}}Q|`$. Separate from its Vandermonde product the factors involving the unique exterior trace $`e^{bh}+e^{-bh}`$. The rest is the compact product at $`b`$. This gives
```math
 B_1(b)\ge d_Q-bh-\frac1s\sum_{j=1}^s
                    \log|1-e^{-bh}e^{ib\theta_j}|^2.                  \tag{1}
```
Minkowski's bound for a totally real field gives $`d_Q\ge\log(n^n/n!)/s=1-o(1)`$. Uniformly for $`bh\le1/4`$ the limsup of the last mean in (1) is at most zero as $`h\to0`$. Indeed the degree tends to infinity by Northcott, and the Weil height of $`\lambda^b`$ is $`bh/(2n)\to0`$. By Bilu its conjugates tend to angular Haar measure. The two radial roots have vanishing proportion, and the integrand takes identical values on inverse compact partners. On any subsequence take $`e^{-bh}\to r\in[e^{-1/4},1]`$. Truncate the logarithm from below at a finite negative constant, use weak convergence of the truncated continuous functions, and take that constant to minus infinity. The limiting circle integral of $`\log|1-rz|^2`$ is zero, including at $`r=1`$. This proves the uniform upper bound by subsequences. Thus every $`B_1(b)`$ with $`bh\le1/4`$ is at least $`3/4-o(1)`$, which proves the initial-block assertion. [Bilu, *Limit distribution of small points on algebraic tori*](https://people.math.harvard.edu/~demarco/Math295/Bilu_equidistribution.pdf).

## Volume of the event on the actual rotation torus

The compact conjugates $`e^{i\theta_j}`$ are multiplicatively independent modulo roots of unity. For a relation, send one chosen conjugate to $`\lambda`$. Only its inverse partner can go to $`\lambda^{-1}`$, and that partner was not selected. Taking absolute values kills that exponent. Applying this to all the chosen conjugates proves independence. Hence the vectors $`u\theta`$ are equidistributed on the full $`s`$-torus by Kronecker–Weyl. At a collision the logarithm tends to minus infinity. The superlevel event is closed, for instance by exponentiating the finite sum to obtain a continuous product. Its Haar measure bounds the upper density. [Salem rotations and compact coordinate independence](fixed-points-in-short-windows-and-the-sharp-salem-threshold.md#exactly-how-many-offsets-a-salem-automorphism-needs).

Write $`\phi_1,\ldots,\phi_s`$ for independent uniform angles. In Haar mean square the expansion of the two-site kernel is
```math
 \log|2\cos x-2\cos y|
        =-2\sum_{j\ge1}\frac{\cos(jx)\cos(jy)}{j}.
```
This follows from the circle logarithm applied to the sum and difference angles. Put $`X_\ell=-\frac2s\sum_{i<j}\cos(\ell\phi_i)\cos(\ell\phi_j)`$. These centered variables are orthogonal across frequencies and each has variance $`(s-1)/(2s)`$. Distinct unordered pairs have zero covariance even if they share a site. The Haar random variable corresponding to $`B_K`$ has expansion $`K^{-1}\sum_{m\le K}\sum_{j\ge1}X_{mj}/j`$. In particular its variance is at most $`\pi^2/(4K)`$, by the gcd weight identity. [Finite energy estimate and gcd kernel](the-discriminant-forces-a-high-frequency-deficit-in-short-power-traces.md#keeping-only-finitely-many-harmonic-terms).

For the exponential estimate truncate the expansion at $`J=\lceil e^K\rceil`$ in the harmonic index $`j`$. The squared mean-square error is at most $`1/(2J)`$: each dilation has this bound by orthogonality, and averaging is a contraction by the triangle inequality. Let $`b_\ell`$ be the nonnegative combined weights after truncation, $`M=KJ`$, and set
```math
 Z_\ell=\sqrt{2/s}\sum_i\cos(\ell\phi_i).
```
The truncated observable is exactly
```math
 \frac12\sum_{\ell\le M} b_\ell(1-Z_\ell^2)+R,\qquad
 R=\frac1{2s}\sum_{i,\ell} b_\ell\cos(2\ell\phi_i).
```
Here $`\mathbb E R=0`$, $`\mathbb E R^2=\sum b_\ell^2/(8s)`$, and $`\sum b_\ell^2\le\pi^2/(2K)`$.

For any fixed $`a>0`$, remove the events where the truncation error or $`R`$ exceeds $`a/4`$ in absolute value. Their probabilities total $`O_a(J^{-1}+s^{-1})`$ by Chebyshev. If the original observable is at least $`a`$, the remaining vector $`Z`$ lies in the convex set
```math
                     \sum_{\ell\le M} b_\ell Z_\ell^2
                         \le\sum_{\ell\le M} b_\ell-a.
```
The vector $`Z`$ is the normalized sum of $`s`$ independent, identically distributed centered vectors with identity covariance. Each has norm at most $`\sqrt{2M}`$. The convex-set Berry–Esseen theorem of Bentkus bounds the difference from the probability of the same set for independent standard normals by $`O(M^{7/4}/\sqrt s)`$. For those normals $`G_\ell`$,
```math
 \log\mathbb E\exp\left(\frac t2\sum_\ell b_\ell(1-G_\ell^2)\right)
 =\frac12\sum_\ell\bigl(tb_\ell-\log(1+tb_\ell)\bigr)
 \le\frac{t^2}{4}\sum_\ell b_\ell^2\qquad(t\ge0).
```
Chernoff's inequality bounds the Gaussian probability by $`\exp(-a^2/(4\sum b_\ell^2))`$. With $`s\ge e^{12K}`$, $`J=\lceil e^K\rceil`$ and $`a=1/2`$, all errors and this probability are $`O(e^{-cK})`$. Finally Voutier's effective Dobrowolski bound gives $`\log s/h^{-1/3}\to\infty`$ along a hypothetical sequence tending to one, so this dimension hypothesis holds at the asserted growing $`K`$. [Bentkus's convex-set theorem](https://www.sciencedirect.com/science/article/pii/S0378375802000940). [Voutier's degree-dependent height bound](https://arxiv.org/abs/1211.3110).

## An effective threshold at the actual trace discriminant

Write $`d_Q=\log|\mathop{\mathrm{disc}}Q|/(2s)`$ as above. For every Salem number of sufficiently large degree and every positive integer $`K\le s^{1/16}`$,
```math
 \begin{gathered}
  1\le u\le d_Q/(4Kh)\quad\Longrightarrow\quad B_K(u)\ge d_Q/2,
  \\ \overline{\mathop{\mathrm{dens}}}\{u:B_K(u)\ge d_Q/2\}
       \le C\big(\exp(-c K d_Q^2)+s^{-1/16}\big).
 \end{gathered}
```
The constants are absolute. The first implication holds for any $`K`$. The threshold and the length of the initial block use the discriminant of the specific input.

For a proof, put $`M=2s`$, $`L=bh`$, $`\rho=1-1/M`$, and let $`\mu_b`$ be the empirical measure on the $`M`$ compact conjugates after taking the $`b`$-th power. The integer discriminant of the full powered polynomial and its two real roots give
```math
 \sum_{j\ge1}\frac{\rho^j}{j}|\widehat\mu_b(j)|^2
 \le E,\qquad
 E=\frac{\log M+2(1+1/M)L+\log16+1}{M}.
```
Indeed the negative log discriminant of the compact factor is at most $`2(M+1)L+M\log16`$. Smoothing its pair kernel costs at most $`-M(M-1)\log\rho/2`$ and the diagonal adds $`M\log M`$ before division by $`M^2`$. [Full Fourier energy inequality for the compact powers](compact-fourier-sampling-and-powered-angular-discrepancy-for-salem-numbers.md#an-effective-discrepancy-estimate-from-the-discriminant).

Apply $`|1-w|\le\rho^{-1/2}|1-\rho w|`$ at $`w=e^{-L}z`$, integrate twice the logarithm against $`\mu_b`$ and expand the smoothed kernel. Inverse compact partners give equal terms. Cauchy–Schwarz and $`\sum_j\rho^j/j=\log M`$ show that the last mean in (1) is at most $`-\log\rho+2\sqrt{E\log M}`$. For $`L\le d_Q/4`$ this is $`o(d_Q)`$ uniformly as $`s\to\infty`$, since $`d_Q\ge1-o(1)`$ by Minkowski. Therefore $`B_1(b)\ge d_Q/2`$ throughout that range. Averaging gives the initial block.

For the density, use the preceding convex-set argument with threshold $`a=d_Q/2`$ and harmonic cutoff $`J=\lfloor s^{1/16}\rfloor`$. The two discarded error probabilities total $`O(s^{-1/16})`$ because $`a`$ is bounded away from zero. The normal approximation error is $`O((KJ)^{7/4}/\sqrt s)=O(s^{-9/32})`$. The Gaussian lower tail is at most $`\exp(-c K d_Q^2)`$, which proves the assertion on this same orbit.

## The discriminant time scale in an actual infinite Salem family

Set $`f=x^3-x-1`$, $`g=1-x^2-x^3`$ and take $`H`$ a sufficiently large positive multiple of thirty. The polynomial
```math
 P_H(x)=\frac{x^H f(x)-g(x)}{x-1}
```
of degree $`N=H+2`$ is irreducible Salem, with root $`\lambda_H`$ tending from below to the real root $`\vartheta`$ of $`f`$. Its polynomial discriminant satisfies
```math
            |\mathop{\mathrm{disc}}P_H|\asymp H^{N-3}\lambda_H^{2H}.
                                                                        \tag{2}
```
In particular $`\log|\mathop{\mathrm{disc}}P_H|/(2N)=\tfrac12\log N+\log\lambda_H+O(\log N/N)`$. These noncyclotomic polynomials approach the logarithmic form of Mahler's discriminant bound to within $`O(\log N/N)`$ per root. The finite deficit test for all signatures therefore persists through a number of powers at least proportional to $`\log N`$ at measures approaching the plastic number. An absolute time ceiling for that test fails even in this restricted family. [Coxeter irreducibility and factorization, Gross, Hironaka and McMullen](https://people.math.harvard.edu/~ctm/papers/home/text/papers/en/en.pdf#page=3).

To prove (2), $`f`$ and $`g`$ have no common or circular root. At every unit-circle zero $`z`$ of $`P_H`$ differentiation of the numerator gives a derivative of modulus $`H|f(z)|(1+O(1/H))`$, uniformly in $`z`$. Division by $`|z-1|`$ gives $`|P_H'(z)|`$. The product of these relative error factors is bounded above and below by absolute positive constants. The product of $`|f(z)|`$ over **all** roots of $`P_H`$ is a fixed nonzero constant, by evaluating the resultant at the three roots of $`f`$, where $`P_H=-g/(x-1)`$. At the expanding root $`|f(\lambda_H)|=|g(\lambda_H)|\lambda_H^{-H}\asymp\lambda_H^{-H}`$, and $`f(\lambda_H^{-1})`$ stays bounded away from zero. Thus the compact-root product of $`|f(z)|`$ is comparable to $`\lambda_H^H`$. Their product of $`|z-1|`$ is comparable to $`H`$ since $`P_H(1)=7-H`$ and the two radial factors stay bounded away from zero. This accounts for $`H^{N-3}\lambda_H^H`$ in the compact derivative product. At $`\lambda_H`$ the derivative of $`P_H`$ has magnitude comparable to $`\lambda_H^H`$ since $`f'(\vartheta)\ne0`$ and the term involving $`Hf(\lambda_H)`$ after differentiating the numerator contributes only $`O(H)`$. Reciprocity gives $`|P_H'(\lambda_H^{-1})|=\lambda_H^{-(N-2)}|P_H'(\lambda_H)|\asymp1`$. Multiplying the derivatives proves (2). For the standard upper discriminant bound, take the Vandermonde determinant and bound its row norms by $`\sqrt N\max(1,|z_i|)^{N-1}`$.
