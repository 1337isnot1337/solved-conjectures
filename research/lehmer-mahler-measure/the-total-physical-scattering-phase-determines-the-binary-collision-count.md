# The total physical scattering phase determines the binary collision count

Let $`D`$ be the transition matrix on $`\mathbb F_p`$ for $`v\mapsto xv+B-B'`$, where $`B,B'`$ are independent fair bits. Delete the physical vertex zero to obtain $`K`$. Write $`q=\mathrm{ord}_p(x)`$, $`Q=\ln p`$, $`n=\lceil\log_2p\rceil`$ and $`u_j=D^j(0,0)`$. Thus $`4^n u_n`$ counts ordered pairs of binary words meeting at time $`n`$. The physical opening has one port at the deleted vertex and all the loss ports in the unitary completion of $`D`$. Write $`S(e^{i\theta})`$ for its scattering matrix and $`\tau(\theta)=\partial_\theta\arg\det S(e^{i\theta})`$ for its total Wigner–Smith delay. [Physical opening and port convention](what-the-physical-first-return-channel-remembers-at-long-times.md)

For every odd prime and every $`1\le j<q`$, one harmonic of the total delay obeys
```math
 u_j\ \le\ 1-\int_0^{2\pi}\tau(\theta)\cos(j\theta)\frac{d\theta}{2\pi}
      \ \le\ j u_j .                                                    \tag{1}
```
At high order $`q>\sqrt p`$, the phase of the single scalar $`\det S`$ also gives a finite exact measurement. For all sufficiently large $`p`$ there is a prescribed odd grid size $`M\ll Q^2(\ln(2Q))^{C}`$, independent of $`x`$, for which the phases at $`\theta_l=(2l+1)\pi/M`$, $`0\le l<M`$, determine **every integer $`4^j u_j`$ through $`j=n`$**. Angular errors of absolute size $`p^{-6}`$ in each measured phase are allowed. The measurement includes all ports and all eigenvalues. It needs no list of individual poles. The earlier scalar return experiment uses the physical zero port. [Return-channel angular measurements](reading-binary-collisions-at-finitely-many-physical-scattering-angles.md)

## The determinant and the original time

Use the unitary completion with block rows $`(D,(I-DD^*)^{1/2})`$ and $`((I-D^*D)^{1/2},-D^*)`$. Order the nonzero physical states first and write the resulting unitary $`\mathcal U`$ with block rows $`(K,C)`$ and $`(B_0,A)`$. The external transfer is $`S(z)=A+zB_0(I-zK)^{-1}C`$. There is access to zero from every site, since differences over a whole order cycle can realize both zero and one, so iterating cycles gives any translation. Thus $`K`$ has spectral radius below one. The Schur complement in the matrix with block rows $`(I-zK,-zC)`$ and $`(B_0,A)`$ gives $`\det(I-zK)\det S(z)`$. Right multiplication by $`\mathcal U^*`$ makes this matrix block upper triangular with diagonal $`K^*-zI,I`$. Consequently
```math
 \det S(z)=c\,\frac{\det(zI-K^*)}{\det(I-zK)},\qquad
 \tau(\theta)=\sum_{\lambda\in\mathrm{Spec}(K)}
             \frac{1-|\lambda|^2}{|e^{i\theta}-\lambda|^2},             \tag{2}
```
with $`|c|=1`$ and algebraic multiplicities. The spectrum is invariant under complex conjugation. Its $`j`$th cosine coefficient in the normalization of (1) is $`\mathrm{Tr}(K^j)`$. For $`j<q`$, each length-$`j`$ difference word acts as an affine map with a unique fixed point, giving $`\mathrm{Tr}(D^j)=1`$. In general the trace difference $`d_j=\mathrm{Tr}(D^j)-\mathrm{Tr}(K^j)`$ counts weighted closed paths visiting zero. Starting there gives the lower bound $`u_j`$, and summing over the $`j`$ possible visit positions gives the upper bound $`j u_j`$. This proves (1).

There is also a pointwise forward-angle measurement. Remove the simple Perron root $`\rho`$ at high order and put $`b_j=\mathrm{Tr}(K^j)-\rho^j`$. The negative of the tail of the cosine coefficients at angle zero is
```math
 X_n=-\sum_{j\ge n} b_j
     =-\sum_{\lambda\ne\rho}\frac{\lambda^n}{1-\lambda},\qquad
 u_n-O(J^2/p)\le X_n\le O(J^2)u_n,                                    \tag{3}
```
where $`J\ll Q^2(\ln(2Q))^C`$ is specified below. Consequently $`-\ln(p^{-1}+|X_n|)=-\ln u_n+O(\ln(2Q))`$. One can keep just $`|\lambda|>1/2`$ in the pole sum with logarithmic error $`o(Q)`$ in this comparison. The previously established absolute contribution from the discarded poles is $`p^{-1+o(1)}`$. This tests the physical forward direction by a signed delayed trace. [Uniform discarded-pole estimate](which-annulus-of-punctured-resonances-determines-binary-collision-entropy.md#a-finite-bound-for-the-discarded-spectrum)

## Uniform control of the non-Perron harmonics

Here and below assume $`q>\sqrt p`$. Use a common integer $`Q\le T\ll Q(\ln(2Q))^C`$ giving $`\|D_0^T\|\le1/2`$ on the nonconstant Fourier space. The physical cofactor estimate gives $`1-1/p\le\rho<1`$ and, with fixed positive constants,
```math
 |b_j|\ll j e^{-c j/T}
           +p\,2^{-\lfloor j/T\rfloor}\mathbf 1_{q\mid j}\qquad(j\ge1).
                                                                         \tag{4}
```
Indeed the Taylor coefficient of the logarithm of the stationary- and Perron-subtracted cofactor bounds $`|d_j-1+\rho^j|`$ by the first term. The nonconstant full trace vanishes unless $`q\mid j`$, and its remaining terms satisfy the second bound. Choose $`J=\lceil C_1 TQ\rceil`$ with $`C_1`$ so large that $`\sum_{j\ge J}|b_j|\le p^{-8}`$. Then $`J<q`$ eventually. At $`n\le j<J`$ we have $`-b_j=d_j-(1-\rho^j)`$, which is at least $`-j/p`$, and at the first index at least $`u_n-n/p`$. Its upper bound is $`j u_n`$ since adding independent digits decreases collision probability. Summing gives (3). [Cofactor and decay bounds at the physical boundary](the-delayed-scattering-intensity-in-an-angular-window.md#removing-the-abel-regulator-at-the-physical-boundary)

For phase unwrapping we need the smaller bound $`\sum_{j\ge1}|b_j|\ll\sqrt T+J^2/p`$. Through $`j<J`$, we have $`|b_j|\le j(v_j+2/p)`$, where $`v_j=u_j-1/p`$. For $`j\le T`$ the distinct-step return bound gives $`v_j\ll j^{-3/2}`$. For $`k\ge1,\ 0\le i<T`$, keeping one full block and contracting the next $`k-1`$ blocks gives $`v_{kT+i}\le2^{1-k}v_T`$. Summation of $`jv_j`$ costs $`O(\sqrt T)`$ in both ranges. [Short-time return bound](what-the-leading-eigenvalue-remembers-after-deleting-one-affine-state.md#a-uniform-tail-for-the-return-probabilities)

## Recovering the integers from midpoint phases

Take $`M`$ to be the least odd integer at least $`4J+3`$. At the grid angles the half-phase after removing the deterministic winding and constant in (2) has a real representative
```math
 \Psi(\theta)=\sum_{j\ge1}\frac{\mathrm{Tr}(K^j)}{j}\sin(j\theta).
                                                                         \tag{5}
```
Indeed $`\det S(e^{i\theta})=c\exp(i(p-1)\theta+2i\Psi(\theta))`$. The grid contains $`\pi`$, where $`\Psi=0`$, so this measurement also determines the constant phase. On the interval from the first to the last grid point the derivative of the Perron contribution is $`(P_\rho(\theta)-1)/2`$, with $`P_\rho`$ its Poisson kernel. Its absolute value is $`O(1+M^2/p)`$. The non-Perron derivative is bounded by the sum of $`|b_j|`$ above. Hence the change of $`2\Psi`$ between successive grid angles is $`o(1)`$. Starting at $`\pi`$, choose the nearest continuous phase at each successive sample in both directions. Errors of at most $`p^{-6}`$ change each recovered $`\Psi`$ by $`O(p^{-6})`$ because the choice of branch is unique throughout. The central seam about angle zero is never crossed.

Let $`\psi_r(\theta)=-\arg(1-r e^{i\theta})`$ for $`0<\theta<2\pi`$, by continuation from $`r=0`$. At $`r=1`$ it is $`(\pi-\theta)/2`$. Write $`\langle\cdot\rangle`$ for the uniform grid mean and define
```math
 Y_k=2\langle(\Psi-\psi_1)\sin(k\theta)\rangle,\qquad
 h_k(r)=2\langle(\psi_r-\psi_1)\sin(k\theta)\rangle .
```
For $`1\le k\le (M-1)/2`$, discrete sine orthogonality and (4) give $`Y_k=b_k/k+h_k(\rho)+O(p^{-6})`$. All alias indices are at least $`M-k>J`$. At $`k=(M-1)/2`$ the main non-Perron coefficient is also within the error. This unused harmonic identifies $`\rho`$ to absolute error $`O(p^{-6})`$. In detail, for every indicated $`k`$,
```math
 h_k'(1)=\left\langle\sin(k\theta)\cot(\theta/2)\right\rangle=1,\qquad
 h_k'(r)=1+O\!\left((p^{-1}+M^2/p^2)\ln(2M)\right)
              \quad(1-1/p\le r\le1).                                   \tag{6}
```
The first grid mean is one because its summand is $`1+\cos(k\theta)+2\sum_{1\le a<k}\cos(a\theta)`$. At radius $`r`$ that summand is divided by $`r+(1-r)^2/(4\sin^2(\theta/2))`$. Its original mean absolute value is $`O(\ln(2M))`$ by the midpoint spacing. This proves (6). Invert the increasing calibration function on $`[1-1/p,1]`$, projecting the noisy measurement onto its value interval if necessary.

At each $`j\le n`$, subtract $`h_j(\rho)`$ using this calibrated root. Multiply by $`j`$ and add $`\rho^j`$ to recover $`\mathrm{Tr}(K^j)`$ with error $`O(jp^{-6})`$. The integer matrix $`4K`$ gives $`4^j\mathrm{Tr}(K^j)\in\mathbb Z`$ and $`4^n\le4p^2`$, so nearest-integer rounding is exact for every large prime. Finally
```math
 \sum_{j\ge0}u_j z^j
  =\frac{\det(I-zK)}{\det(I-zD)}
  =\exp\!\left(\sum_{j\ge1}d_j z^j/j\right).
```
The recovered $`d_j=1-\mathrm{Tr}(K^j)`$ through degree $`n`$ give $`u_n`$ exactly by formal multiplication. Formula (1) and the exact phase measurement recover the ordinary first-block observable. A uniform fixed power saving for it at high order remains open.
