# When the proper-time integral sees the rare affine modes

At an odd prime $`p`$ put $`Q=\ln p`$, $`n=\lceil\log_2p\rceil`$ and take a multiplier $`x`$ of order greater than $`\sqrt p`$. Let $`T`$ be the transition operator of $`v\mapsto xv+Z`$, with $`Z=0`$ of probability $`1-1/n`$ and $`Z=\pm1`$ each of probability $`1/(2n)`$. Delete the physical state zero from $`I-T`$, obtaining the square matrix $`M`$ of size $`p-1`$. Write $`A=n^2M^*M`$ and $`h=\lceil Q\rceil`$. Fix $`t>0`$. Consider the positive normalized trace
```math
 Z_x(t)=\frac{1}{(p-1)\Gamma(h)}
       \int_0^\infty v^{h-1}e^{-v}\mathop{\mathrm{Tr}}e^{-tv A}\,dv
       =\frac{1}{p-1}\mathop{\mathrm{Tr}}(I+t A)^{-h}.                   \tag{1}
```
The exponential factor is the Abel damping in the Schwinger proper-time integral. Its gamma weight has mean $`h`$ and variance $`h`$. Every finite matrix satisfies (1) by integrating each eigenvalue of $`A`$. [Vassilevich, *Heat kernel expansion: user's manual*](https://arxiv.org/abs/hep-th/0306138)

Write $`Y=|\{\sum_{j=0}^{n-1} b_jx^j:b_j\in\{0,1\}\}|`$. Along every sequence of the indicated primes and multipliers,
```math
            Y=p^{o(1)}\quad\Longleftrightarrow\quad Z_x(t)=p^{-o(1)}.       \tag{2}
```
In particular Lehmer's conjecture is equivalent to a fixed power saving in (1), uniformly in the prime and multiplier, for any one prescribed $`t>0`$. A plain heat trace at time $`tQ`$ in the units of $`A`$ gives the same criterion.

For an explicit estimate, let $`E=-\ln\Pr(X=X')`$ for independent sums of the fair binary words at this width. When $`E=o(Q)`$, one has
```math
  -\ln Z_x(t) \le
      \left[3\left(\frac{\pi^2t}{16}\right)^{1/3}+o(1)\right]Q^{1/3}E^{2/3}.    \tag{3}
```
The coefficient is attained in the following precise sense. Suppose $`x`$ reduces a nontorsion algebraic unit of degree $`d`$ and logarithmic Mahler measure $`H\to0`$. If $`d\ln(2Q)=o(QH^{2/3})`$, then at every such prime
```math
    \frac{-\ln Z_x(t)}{QH^{2/3}}
      \longrightarrow 3\left(\frac{\pi^2t}{16(\ln 2)^2}\right)^{1/3}.        \tag{4}
```
The identical equivalent holds for the normalized trace of $`e^{-tQA}`$. In the subregime $`d\ln(2Q)=o(QH)`$, the observed $`E`$ is asymptotic to $`nH`$, so (4) attains the right side of (3). Existence of algebraic units with $`H\to0`$ is itself open. [Finite-word upper and lower entropy estimates](from-one-heavy-binary-fiber-to-the-entire-prime-cycle-entropy-profile.md#following-the-same-source-to-later-widths)

## Going from a count to the integral

Let $`C(a)`$ count singular values of $`M`$ at most $`a/n`$. Its difference from the count on the nonconstant Fourier frequencies is bounded by an absolute constant, by adjoining the removed coordinate and applying the rank inequality. Monotonicity gives
```math
 \frac{C(a)}{p-1}(1+ta^2)^{-h}
       \le Z_x(t)\le \frac{C(a)}{p-1}+(1+ta^2)^{-h}.                   \tag{5}
```
If $`Y=p^{o(1)}`$, each fixed $`0<a<1`$ has $`C(a)=p^{1-o(1)}`$. From the first inequality the upper limit of $`-Q^{-1}\ln Z_x(t)`$ is at most $`\ln(1+ta^2)`$. Let $`a\downarrow0`$. Conversely $`Z_x(t)=p^{-o(1)}`$ in the second inequality forces $`C(1/2)=p^{1-o(1)}`$, which gives the required support bound. The same argument applies to the heat kernel with weight $`e^{-tQa^2}`$. At each fixed time in the units of $`A`$, the leading heat trace is universal over the multipliers. The growing $`h`$ in (1) retains the rare part of the count. [Fixed-threshold equivalence and bulk trace](the-spectral-threshold-for-one-expected-noise-step-in-a-binary-window.md)

For (3) choose $`a=(\pi E/(4tQ))^{1/3}`$. Then $`a\to0`$ and $`E=o(na)`$. The lower count from the observed modular collision probability gives $`\ln[p/(1+C(a))]\le(\pi/2+o(1))E/a+O(\ln n)`$. This count is exponentially large in $`Q`$, and $`Q^{1/3}E^{2/3}\gg\ln n`$ since $`E\ge\ln 2`$. Substituting it in (5) gives (3) by minimizing $`\pi E/(2a)+tQa^2`$. The same upper bound holds for the negative logarithm of the heat trace. [Packet estimate from the ordinary binary collision](how-far-below-the-sparse-noise-threshold-a-power-saving-holds.md#a-lower-bound-from-the-observed-collision-probability)

## The singular-value intervals that contribute

Put $`c_0=\pi/(2\ln2)`$ and $`L=QH^{2/3}`$. In (4), $`L\to\infty`$. At every fixed $`y>0`$ the count at $`a=yH^{1/3}`$ satisfies
```math
      \frac{1}{L}\ln\frac p{1+C(yH^{1/3})}\longrightarrow \frac{c_0}{y}.       \tag{6}
```
Indeed the threshold in the relative quantile estimate at $`m=\lfloor bQ/H\rfloor`$ is $`2n\sin(\pi/(4m+2))\sim c_0H/b`$ in the units of $`a`$. Take $`b=c_0H^{2/3}/y`$ and squeeze with $`(1\pm\epsilon)b`$. These values have $`H=o(b)`$ and $`d\ln(2Q)=o(bQ)`$. Since $`L=o(Q)`$, the one added to the count has no effect. [Finite relative quantile](how-far-below-the-sparse-noise-threshold-a-power-saving-holds.md#the-scale-of-a-small-mahler-measure)

The normalized number of modes with $`uH^{1/3}<ns\le vH^{1/3}`$, for $`0<u<v`$, consequently has logarithm $`-(c_0/v+o(1))L`$. The contribution per mode in that interval to the unnormalized integrand after performing the integral has log weight between $`-(tv^2+o(1))L`$ and $`-(tu^2+o(1))L`$. Partition a fixed compact interval of positive $`y`$ into subintervals. For the lower tail $`y\le u`$ bound all weights by one and apply (6). For the upper tail $`y>v`$ bound the normalized count by one and each weight by $`(1+tv^2H^{2/3})^{-h}`$. Taking $`u\downarrow0`$, $`v\uparrow\infty`$ and shrinking the mesh gives
```math
 \lim\frac{-\ln Z_x(t)}{L}
       =\inf_{y>0}\left(\frac{c_0}{y}+ty^2\right)
       =3\left(\frac{c_0^2t}{4}\right)^{1/3}.
```
The minimum occurs at $`y=(c_0/(2t))^{1/3}`$. The same proof applies after replacing each weight by $`e^{-tQ(ns)^2}`$. The single mode created by the puncture contributes at most $`1/(p-1)`$. This is exponentially smaller than the contribution from these intervals.

## Reaching the contribution from the deleted vertex

Assume only $`H\to0`$ and $`d\ln(2Q)=o(Q)`$. For each fixed $`t>0`$, the proper time $`tQ/H^2`$ in the units of $`A`$ gives
```math
 -\frac1Q\ln\left(\frac1{p-1}\mathop{\mathrm{Tr}} e^{-tQ A/H^2}\right)
       \longrightarrow \min\left\{1,3\left(\frac{c_0^2t}{4}\right)^{1/3}\right\}.     \tag{7}
```
For $`y>c_0`$ the fixed-quantile formula gives $`Q^{-1}\ln[p/(1+C(yH))]\to c_0/y`$. For $`0<y\le c_0`$ it gives limit one, by monotonicity at equality. The physical puncture contributes a singular value $`s_*\sim1/(pn)`$, hence weight $`1-o(1)`$ in (7) since $`Q/(pH)^2\to0`$ by Dobrowolski's degree bound. The same finite-mesh argument on $`y>c_0`$ gives rate $`\min\{1,\inf_{y>c_0}(c_0/y+ty^2)\}`$. The unrestricted minimum is attained inside this interval whenever its value is below one. This proves (7). An Abel integral giving the same rate uses (1) with $`h=\lceil Q^2\rceil`$ and $`t`$ there replaced by $`tQ/(hH^2)`$. On every fixed compact interval of $`y=ns/H`$ the rate of its kernel tends uniformly to $`ty^2`$, and its upper tail has the same monotone bound. [Quantiles](how-far-below-the-sparse-noise-threshold-a-power-saving-holds.md#the-scale-of-a-small-mahler-measure) · [Size of the puncture mode](the-spectral-threshold-for-one-expected-noise-step-in-a-binary-window.md#the-heat-integral-and-removal-of-its-regulator)

There is an unconditional comparison across all high-order marks. Put $`F(Q)=(\ln(4+Q)/\ln\ln(4+Q))^3`$. At $`a=c/[F(Q)\ln(2F(Q))]`$ with a sufficiently small absolute $`c>0`$, every such mark satisfies $`C(a)\le p^{1/2}+O(1)`$. Thus (5) gives $`Z_x(a^{-2})\le p^{-1/2+o(1)}`$ at every prime. Obtaining $`Z_x(1)\le p^{-\epsilon}`$ uniformly for any $`\epsilon>0`$ would give the fixed-time-factor bound in (2). [Every-prime count below a shrinking cutoff](how-far-below-the-sparse-noise-threshold-a-power-saving-holds.md#uniform-counting-at-every-high-order-multiplier)
