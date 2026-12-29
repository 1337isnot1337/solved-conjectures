# How much entropy the complete parity rings can supply

At a degree-preserving square of an algebraic unit, the exact collision loss of the even–odd split bounds one third of the fair binary collision entropy in a finite ring. The test uses every power in the lane, including at the first split of the original word. The exact loss splits into the cost of membership in the common parity lattice and the loss between the two laws conditioned on membership. The entire membership cost is sublinear whenever the polynomial root discriminant satisfies $`\ln(d/|\mathrm{disc} P|^{1/d})=o(R)`$ at bounded logarithmic Mahler measure and growing physical width $`2dR`$. For the finite-ring entropy bound to contribute linearly, a single binary word must have a positive rate at one of finitely many effective strides. For each fixed nontorsion source, the conditional affinities account for the positive entropy rate as the width grows.

## The ring at one square

Let $`\beta`$ be an algebraic unit for which $`\beta`$ and $`y=\beta^2`$ have the same degree $`\delta`$. Put $`L=\mathbb Z[y]`$, $`O=\mathbb Z[\beta]`$ and $`S=L\cap\beta L`$. Let $`P`$ be the monic minimal polynomial of $`\beta`$ and write $`P(T)=P_0(T^2)+TP_1(T^2)`$. The finite ring which separates the two parity lanes is

```math
 Q=L/S\simeq\mathbb Z[Y]/(P_0(Y),P_1(Y)).                              \tag{1}
```

Indeed $`y`$ is a unit in $`L`$, so $`\beta^2 L=L`$, $`\beta S=S`$, and $`S`$ is stable under multiplication by $`L`$ and by $`\beta`$. Thus it is an ideal of both orders. The map from $`\mathbb Z[Y]`$ sends $`Y`$ to $`y`$ modulo $`S`$. A polynomial $`u`$ belongs to its kernel precisely when $`\beta u(y)=v(y)`$ for some integral polynomial $`v`$. Dividing $`Tu(T^2)-v(T^2)`$ by the monic $`P`$ shows that $`u`$ is the odd component of a multiple $`P(T)[C(T^2)+TD(T^2)]`$, so $`u=P_0D+P_1C`$. Conversely every such odd component gives $`\beta u(y)\in L`$ by evaluating the product at $`\beta`$. The two orders have the same rational span, so $`S`$ has finite index in $`L`$. The zero ring is allowed. Additively $`O/S`$ is the direct sum of $`L/S`$ and $`\beta L/S`$, which multiplication by $`\beta`$ exchanges. In particular $`O/S\simeq Q[T]/(T^2-\bar y)`$ as rings, where $`\bar y`$ is the image of $`y`$ in $`Q`$. Multiplication by $`\beta`$ also identifies $`Q`$ with the additive group $`O/L`$. The earlier direct estimate for finite lane quotients used this presentation. Here we bound the loss above the exact terminal term of the single-word telescope. [Finite lane quotients and the parity presentation](what-finite-quotients-add-to-the-original-binary-word-after-splitting-its-positions.md#an-original-word-bound-from-the-quotient-at-each-lane).

## A fair word in the entire quotient

For positive integers $`r,w`$ let $`Z`$ be the sum in $`Q`$ of $`r`$ independent fair binary words on the same $`w`$ powers $`1,\bar y,\ldots,\bar y^{w-1}`$. For a finite random variable $`X`$ write $`E(X)=-\ln\Pr(X=X')`$, with $`X'`$ an independent copy. Let $`\nu`$ be the native law on $`L`$ of the difference between two independent sums of $`r`$ such words evaluated at $`y`$. Put $`\pi(v)=\nu(v)^2/\sum_u\nu(u)^2`$ and let $`a`$ be the Hellinger affinity of $`\pi`$ and its pushforward by $`\beta`$. Then

```math
 -\ln a\ \ge\ \tfrac{1}{3} E(Z).                                           \tag{2}
```

The two laws meet only on $`S`$ and each assigns it mass $`\pi(S)`$, so Cauchy–Schwarz gives $`a\le\pi(S)`$. Character orthogonality gives $`\pi(S)=|Q|^{-1}\sum_\chi\widehat\pi(\chi)`$, with $`\chi`$ pulled back to $`L`$. The sitewise Fourier bound gives $`\widehat\pi(\chi)\le\prod_{i=0}^{w-1}g_r(\chi(\bar y^i))`$, where $`\chi`$ takes values in $`\mathbb R/\mathbb Z`$ and $`g_r(t)=\cos^{4r}(\pi t/2)+\sin^{4r}(\pi t/2)`$. [Sitewise Fourier bound (3)](dyadic-collision-losses-add-above-the-terminal-prediction-bound.md).

We have $`g_r\le g_1^r`$ by expanding the positive power, and $`g_1(t)=3/4+\cos(2\pi t)/4`$. This is the characteristic function of the difference of two fair bits that have correlation $`1/2`$ in sign coordinates. Keep the first bit with probability $`1/2`$ and otherwise use an independent fair bit. Thus the character mean of $`\prod_{i=0}^{w-1}g_1(\chi(\bar y^i))^r`$ equals the probability of coincident endpoints when one fair $`rw`$-bit input to $`Z`$ is passed through independent Boolean noise of correlation $`1/2`$. This retains every exponent, including when $`r=1`$.

For each endpoint $`z`$ let $`f_z`$ be its fiber indicator on the Boolean cube and $`\mu(z)`$ its fair mass. With $`T_s`$ the Boolean noise operator of correlation $`s`$, Bonami–Beckner gives $`\langle f_z,T_{1/2}f_z\rangle=\|T_{1/\sqrt{2}}f_z\|_2^2\le\|f_z\|_{3/2}^2=\mu(z)^{4/3}`$. Hölder gives $`\sum_z\mu(z)^{4/3}\le(\sum_z\mu(z)^2)^{1/3}(\sum_z\mu(z))^{2/3}`$. Summing the fiber comparisons proves (2). [Boolean noise estimate for binary endpoint fibers](biased-packets-inside-the-support-of-one-original-binary-word.md).

One arithmetic condition makes $`Q`$ retain the entire native partition of the stacked words. Let $`J_0=[L:S]`$ and write $`H(y)`$ for the logarithmic Mahler measure of the minimal polynomial of $`y`$. A difference $`F`$ of two stacked words has degree below $`w`$ and coefficients of absolute value at most $`r`$. If $`0\ne F(y)\in S`$, then $`F(y)L\subset S`$ gives $`J_0\le |N_{\mathbb Q(y)/\mathbb Q}F(y)|\le(rw)^\delta\exp((w-1)H(y))`$. Thus strict inequality $`J_0>(rw)^\delta\exp((w-1)H(y))`$ guarantees faithfulness. Estimate (2) holds at every size and also for the output in any quotient of $`Q`$, since a further map increases the fair collision probability or leaves it unchanged.

## The sum at the physical width

For an algebraic unit $`\alpha`$ of degree $`d`$ and logarithmic Mahler measure $`H`$, put $`\beta_j=\alpha^{2^j}`$, $`\delta_j=\deg\beta_j`$, $`e_j=d/\delta_j`$, $`r_j=2^j/e_j`$ and let $`P_j`$ be the monic minimal polynomial of $`\beta_j`$. At a square the degree either stays the same, in which case $`r_j`$ doubles and $`e_j`$ stays fixed, or halves, in which case $`r_j`$ stays fixed and $`e_j`$ doubles. Since there are only finitely many degree drops, each dyadic effective stride $`r`$ occurs immediately before exactly one degree-preserving square.

Choose an endpoint $`J`$, put $`R=r_J`$ and $`M=2dR`$, and let $`\mathcal J`$ be the degree-preserving steps $`j\lt J`$. At such a step form $`Q_j`$ by (1) for $`\beta_j`$, and let $`E_j`$ be the entropy of $`Z_j`$ from (2) with $`r=r_j`$ and $`w=w_j=M/2^{j+1}=dR/(e_jr_j)`$. These widths are integers. If $`T`$ is the exact terminal contribution and $`E_M(\alpha)`$ the fair collision entropy of the original native word, the dyadic telescope yields

```math
 E_M(\alpha)\ \ge\ T+\tfrac{1}{3} S_R,\qquad
 S_R=\sum_{j\in\mathcal J}e_j E_j .                                     \tag{3}
```

At degree drops the two native lanes split independently, giving the exact cancellation in the telescope. On the remaining steps use (2), or the larger of (2) and the previously proved bounds for that step. At $`r=1`$ the finite observable is itself a single $`w`$-site fair word. At $`r>1`$ the stacks enter through the exact split, so (3) always bounds one original width-$`M`$ word. In the near-ceiling regime of the slow-prime theorem the mean of $`E_j/\delta_j`$ tends to zero over the charged steps, since it is at most three times the corresponding normalized mean of $`-\ln a_j`$. A uniform inequality $`S_R\ge cM`$ for a fixed $`c>0`$ would certify a positive linear native rate at those widths. No such lower bound is known. Formula (2) contributes zero when the finite ring is the zero ring. [Exact terminal term and near-ceiling condition (5)](dyadic-collision-losses-add-above-the-terminal-prediction-bound.md#a-necessary-joint-condition-at-the-original-prime). [Upper bound for the clipped arithmetic and real-direction tests](real-directional-losses-at-the-dyadic-splits-of-one-binary-word.md#the-same-original-sites).

## Discriminant capacity at each stopping time

Write $`D_j=|\mathrm{disc}(P_j)|^{1/\delta_j}`$ and $`g_j=\ln(\delta_j/D_j)`$. The total logarithmic size available in the complete parity rings satisfies the exact identity

```math
 2\sum_{j\in\mathcal J} e_j\ln|Q_j|=d(g_0-g_J).                       \tag{4}
```

At equal degree (1) gives $`|Q_j|=[\mathbb Z[\beta_j]:\mathbb Z[\beta_j^2]]`$. The discriminants of the two integral bases differ by the square of their index, so $`d(g_j-g_{j+1})=2e_j\ln|Q_j|`$. At a degree drop the two monic polynomials $`P_j(T)`$ and $`P_{j+1}(T^2)`$ coincide, and $`|\mathrm{disc}(P_j)|=2^{\delta_j}|\mathrm{disc}(P_{j+1})|^2`$. To see this, evaluate the derivative $`2T P'_{j+1}(T^2)`$ on every root and use the unit constant. Thus $`D_j=2D_{j+1}`$ and $`g_j=g_{j+1}`$ at the drop. Summing proves (4).

The Vandermonde column at a root $`z`$ has norm at most $`\sqrt{\delta_j}\max(1,|z|)^{\delta_j-1}`$. Hadamard gives $`|\mathrm{disc}(P_j)|\le\delta_j^{\delta_j}\exp(2(\delta_j-1)H(P_j))`$. Each powered conjugate occurs $`e_j`$ times, so $`H(P_j)=r_jH`$ and $`g_j\ge-2r_jH`$. For a dyadic $`1\le s\le R`$, stop at the first $`j\le J`$ with $`r_j=s`$, taking $`j=0`$ at $`s=1`$. Its preceding charged levels are exactly the ones with $`r\lt s`$. Any subsequent degree drops at $`s`$ leave $`g`$ unchanged. Consequently

```math
 \sum_{r\lt s}e_jE_j\ \le\ \sum_{r\lt s}e_j\ln|Q_j|
       \ \le\ d(g_0/2+sH).                                               \tag{5}
```

Here $`r`$ indexes its unique charged step $`j`$. A degree drop makes no contribution of its own.

## How much can come from late strides

Put $`b(r)=-\ln[4^{-r}\binom{2r}{r}]`$. The raw stacked digits of two independent inputs agree at every site with probability $`\exp(-w_j b(r))`$. Thus $`E_j\le w_j b(r)`$. The central binomial probability is the largest of $`2r+1`$ probabilities, so $`b(r)\le C\ln(2r)`$. Since $`e_jw_j/M=1/(2r)`$, this gives

```math
 \frac{S_R}{M}=\tfrac{1}{2}\sum_{r\lt R}\frac{E_j}{r w_j},\qquad
 \frac{1}{M}\sum_{s\le r\lt R}e_jE_j\ \le\ C\frac{\ln(2s)}{s}.                \tag{6}
```

The tail runs over dyadic $`r=2^a s`$ and $`\sum_{a\ge0}2^{-a}(\ln(2s)+a\ln2)\ll\ln(2s)`$. Combining (5) and (6), for every allowed $`s`$ we have

```math
 \frac{S_R}{dR}\ \le\ \frac{g_0}{2R}+\frac{sH}{R}
                          +C\frac{\ln(2s)}{s}.                           \tag{7}
```

If $`R\to\infty`$ and $`H`$ is bounded, choose a dyadic $`s`$ comparable to $`\sqrt{R\ln(2R)}`$. Then $`S_R/(dR)\le\max(0,g_0)/(2R)+O((1+H)\sqrt{\ln(2R)/R})`$. In particular $`S_R=o(M)`$ whenever $`\max(0,g_0)=o(R)`$, including every fixed algebraic unit along growing widths of this form. Conversely a positive lower bound on $`S_R/M`$ along a bounded-height family with $`R\to\infty`$ requires $`\liminf g_0/R>0`$. The exact terminal term satisfies $`T\le2d b(R)=o(M)`$, by taking all stacked signed digits zero. These upper bounds apply to the certificate in (3). The exact affinity losses can be larger, and the original growth rate remains open.

Finally, let $`W_j`$ be one fair $`w_j`$-site word in $`Q_j`$. Convolution monotonicity and the event that the two inputs collide separately in each of $`r`$ stacks give $`E(W_j)\le E_j\le r E(W_j)`$. Along a sequence with $`R\to\infty`$, one has $`\liminf S_R/M>0`$ if and only if there is a fixed finite set of dyadic effective strides on which $`\liminf \max_r E(W_j)/w_j>0`$. For the forward implication choose $`s`$ in (6) so the tail is smaller than half the assumed aggregate lower bound. The first identity of (6) then forces one of the finitely many single-word rates at $`r\lt s`$ to be bounded below. Conversely a positive maximum on a fixed finite set yields a positive aggregate by $`E_j\ge E(W_j)`$. For a positive upper limit one can pass to a subsequence and use a single fixed $`r`$. The physical power $`2^j=e_jr`$ can still grow.

## The loss after conditioning on the common lattice

At every degree-preserving step let $`p_j=\pi_j(S_j)`$, where $`\pi_j`$ is the normalized square of the native signed return law $`\nu_j`$ at that step. Put $`\pi_j^\circ=\pi_j(\,\cdot\mid S_j)`$ and let $`a_j^\circ`$ be the Hellinger affinity of $`\pi_j^\circ`$ and its pushforward by $`\beta_j`$. The mass at zero is positive, so these conditional laws and logarithms are defined. The native law $`\pi_j`$ and its pushforward meet only on $`S_j`$ and both assign it mass $`p_j`$, since multiplication by $`\beta_j`$ preserves $`S_j`$. Factoring this mass out of the Hellinger sum gives $`a_j=p_j a_j^\circ`$. Thus the original entropy satisfies the exact identity

```math
 E_M(\alpha)=T+A_R+I_R,\qquad
 A_R=\sum_{j\in\mathcal J}e_j(-\ln p_j),\qquad
 I_R=\sum_{j\in\mathcal J}e_j(-\ln a_j^\circ).                          \tag{8}
```

The membership cost obeys $`-\ln p_j\le\ln|Q_j|`$. Indeed $`\widehat\nu_j`$ is a product of nonnegative even powers of cosines on the native character torus. The Fourier coefficient $`\widehat\pi_j(\chi)`$ is the convolution of $`\widehat\nu_j`$ with itself, divided by the positive coefficient at zero, and hence is nonnegative for every character. Fourier inversion on the finite quotient in (1) gives $`p_j=|Q_j|^{-1}\sum_\chi\widehat\pi_j(\chi)\ge1/|Q_j|`$, since the trivial term equals one. This is an upper bound on the exact loss from testing membership in the common parity lattice.

For the tail write $`U_{r,\ell}(\beta)`$ for the probability that two independent sums of $`r`$ fair length-$`\ell`$ words have equal value at $`\beta`$. The exact split gives $`a_j=U_{r,2w_j}(\beta_j)/U_{2r,w_j}(\beta_j^2)`$ for $`r=r_j`$. Its denominator is at most one. All $`2w_j`$ raw stacked digits in two inputs agree with probability $`\exp(-2w_j b(r))`$, so $`-\ln a_j\le2w_j b(r)`$. Both terms $`-\ln p_j`$ and $`-\ln a_j^\circ`$ are nonnegative and bounded by this same loss. Applying (4) at the stopping time in (5), then summing the dyadic tail as in (6), gives for $`1\le s\le R`$ dyadic

```math
 \frac{A_R}{dR}\le\frac{g_0}{2R}+\frac{sH}{R}
                       +C\frac{\ln(2s)}{s},\qquad
 \frac{1}{M}\sum_{s\le r\lt R}e_j(-\ln a_j^\circ)
                       \le C\frac{\ln(2s)}{s}.                           \tag{9}
```

If $`R\to\infty`$, $`H`$ is bounded and $`\max(g_0,0)=o(R)`$, the same choice of $`s`$ as in (7) gives $`A_R=o(M)`$. Since $`T\le2d b(R)=o(M)`$, it follows that $`E_M(\alpha)/M-I_R/M\to0`$. This also holds at every fixed algebraic unit as the width grows. For a fixed nontorsion unit the reflected native collision bound gives $`E_M(\alpha)\ge M I(H)`$ with $`I(H)>0`$. Thus in that case the conditional affinities carry a positive rate, and (9) shows that a positive proportion of it must occur at bounded effective strides. Neither the bound on common-lattice membership nor the tail estimate supplies a uniform lower bound on the conditional loss as the source varies. [Reflected native collision bound](what-many-simultaneous-power-relations-cost-in-one-binary-word.md#bounding-codimension-from-the-word-itself).
