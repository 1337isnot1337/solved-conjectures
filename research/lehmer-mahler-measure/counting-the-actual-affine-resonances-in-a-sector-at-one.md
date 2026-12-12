# Counting the actual affine resonances in a sector at one

Let $`D`$ be the transition matrix of $`v\mapsto xv+B-B'`$ on $`\mathbb F_p`$, where $`B,B'`$ are independent fair bits. Delete the physical vertex zero to get the principal submatrix $`K`$. Write $`Q=\ln p`$, $`n=\lceil\log_2 p\rceil`$, $`u_n=D^n(0,0)`$ and $`E=-\ln u_n`$. Suppose $`x`$ has order $`q>\sqrt p`$. This note counts eigenvalues of $`K`$ with algebraic multiplicity. Remove its simple real Perron eigenvalue $`\rho`$. At sufficiently large primes let
```math
  r_0=e^{1/n}/4,\qquad M=\#\{\lambda\in\mathrm{Spec}(K):|\lambda|>r_0\}.
```
The radial estimate gives $`\ln(2+M)=o(Q)`$ uniformly in the multiplier. Also $`1-\rho\le1/p`$. [Radial Jensen estimate](the-angular-resonance-count-for-a-single-deleted-affine-state.md#fourier-cycles-and-both-sides-of-the-annulus) · [Physical Perron pole](the-delayed-scattering-intensity-in-an-angular-window.md)

## A measurement using only the eigenangles in a prescribed sector

Fix $`1/2\le r<1`$ and $`0<\theta\le\pi`$. Form a signed sum over the resonances with $`|\lambda|>r`$ and $`|\arg\lambda|<\theta`$, excluding $`\rho`$:
```math
 S=\sum_\lambda\lambda^n\left(\frac{1+\lambda}{2}\right)^n,\qquad
 B=\frac{2n+e}{p}+M\big[r^n+\max(1/2,\cos(\theta/2))^n\big].
```
Then $`S`$ is real and
```math
                    u_n^2-B\le -S\le 2n u_n+B .                        \tag{1}
```
Thus a uniform bound $`|S|\le p^{-\delta}`$ for some fixed $`\delta>0`$ at every sufficiently large admissible mark is equivalent to Lehmer's conjecture, for **each** prescribed sector of this form. Its aperture restricts the arguments of the resonances themselves. When $`E=o(Q)`$, the sum is negative and $`|S|=p^{-o(1)}`$. The condition on the signed sum is stronger information than a count of the terms. [Original collision criterion](one-prescribed-sign-sequence-detects-all-slow-finite-power-sums.md) · [The annular moment and its physical scattering observation](which-annulus-of-punctured-resonances-determines-binary-collision-entropy.md)

Indeed for $`1\le t<q`$ the affine permutation associated to each difference word fixes exactly one starting point. Its total trace contribution disappears upon puncturing if that closed path meets zero. The chance of starting at zero is $`u_t`$, and a union bound over the $`t`$ possible rotations bounds the chance of meeting it by $`t u_t`$. Hence $`d_t=1-\mathrm{Tr}(K^t)`$ satisfies $`u_t\le d_t\le t u_t`$. Adding independent digits decreases collision probability, while requiring zero on two independent consecutive blocks gives $`u_{2n}\ge u_n^2`$. Average $`d_{n+j}`$ with $`j`$ binomial of parameters $`n,1/2`$. Its mean is between $`u_n^2`$ and $`2n u_n`$, since $`2n<q`$ for large $`p`$. The averaging multiplies each $`\lambda^n`$ by $`((1+\lambda)/2)^n`$. The stationary term minus the Perron contribution has magnitude at most $`2n/p`$. All roots of modulus at most $`r_0`$ together cost at most $`p r_0^n\le e/p`$. The other discarded roots either have modulus at most $`r`$ or satisfy $`|(1+\lambda)/2|\le\max(1/2,\cos(\theta/2))`$, by maximizing on the radial segment at fixed angle. These bounds prove (1). At fixed $`r,\theta`$, $`B`$ admits a uniform power saving.

## How many nonreal poles approach one at the same multiplier?

Along **any** sequence of these marks with $`E=o(Q)`$, let $`0<\delta\le1/2`$ satisfy
```math
                   n\delta\ge200\,[E+\ln(2+M)] .
```
Then the open disk $`|1-\lambda|<\delta`$ contains at least
```math
            \left\lfloor\frac{Q-4\ln(2n)}{E}\right\rfloor
                    =(1-o(1))\frac{Q}{E}                                \tag{2}
```
**nonreal** resonances for all sufficiently large primes in the sequence. One can take $`\delta=200[E+\ln(2+M)]/n\to0`$. The result applies to the same prime and multiplier at which the slow original collision is observed. Previously the power-sum argument gave a lower bound of order $`\delta n/E`$ in this disk. The additional radial count allows most of the averaging times to be spent on the original return. [Earlier nonreal count and power-sum test](how-many-nonreal-eigenvalues-a-slow-punctured-affine-walk-forces.md#counting-eigenvalues-by-the-signs-of-their-power-sums)

Here are finite estimates for the shrinking disk. Take $`L=\lceil4/\delta\rceil`$, $`\phi(z)=L^{-1}\sum_{j=0}^{L-1}z^j`$, and any positive integer $`s`$ with $`h=n-s(L-1)\ge1`$. Put $`y_\lambda=\lambda^h\phi(\lambda)^s`$. For each integer $`k\ge1`$ with $`kn<q`$, set
```math
 S_k=\sum_{\substack{|1-\lambda|\lt\delta \\ \lambda\ne\rho}}y_\lambda^k,
 \qquad
 B_k=\frac{kn}{p}+p r_0^{kh}+M2^{-ks}.
```
Then
```math
                      e^{-kE}-B_k\le -S_k\le kn\,u_h+B_k.              \tag{3}
```
The nonnegative coefficients of $`z^{kh}\phi(z)^{ks}`$ sum to one and select times from $`kh`$ to $`kn`$. On that interval $`u_t\ge u_{kn}\ge u_n^k`$ by independent returns on $`k`$ consecutive blocks of length $`n`$, and $`u_t\le u_h`$. Averaging the trace defect gives (3): the Perron loss is at most $`kn/p`$, the bulk costs at most $`p r_0^{kh}`$, and outside the disk the geometric series gives $`|\phi(\lambda)|\le 2/(L\delta)\le1/2`$.

To prove (2), take $`A=E+\ln(2+M)`$ and $`s=\lceil10A\rceil\le11A`$, using $`E\ge\ln2`$ by conditioning on one bit. Then $`s(L-1)\le44A/\delta<n/4`$. For every $`k`$ through the asserted integer cutoff, $`kn=O(n^2)<q`$ and $`e^{-kE}\ge(2n)^4/p`$, which pays the Perron loss. Also $`p r_0^{kh}\le p e^k p^{-3k/2}\le p^{-2k/5}`$ eventually, which is $`o(e^{-kE})`$ uniformly since $`E=o(Q)`$. The last error satisfies $`M2^{-ks}<e^{-kE}/4`$ by the choice of $`s`$. Thus all these power sums are strictly negative. The real roots inside the disk are positive, with $`y_\lambda\ge0`$. Removing them preserves strict negativity. Over the remaining conjugate multiset, the polynomial $`\prod_\lambda(1-y_\lambda z)`$ is the exponential of $`-\sum_{j\ge1}(\sum_\lambda y_\lambda^j)z^j/j`$ as a formal power series. Each coefficient through the claimed degree is strictly positive, so at least that many nonreal roots are present. This lower bound alone provides one direction of a counting criterion. The equivalence in (1) uses a measured moment.
