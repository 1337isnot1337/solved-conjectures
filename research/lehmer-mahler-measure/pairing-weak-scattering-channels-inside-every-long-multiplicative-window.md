# Pairing weak scattering channels inside every long multiplicative window

Fix $`a=128/129`$ and $`r=1/a`$. At an odd prime $`p`$ let $`x`$ have order $`q>\sqrt p`$. Put $`Q=\ln p`$, $`n=\lceil\log_2p\rceil`$, and let $`u_j`$ be the collision probability of fair binary sums on $`1,x,\ldots,x^{j-1}`$. Use the scattering matrix $`S(a)`$ of the binary difference walk with physical zero deleted and all loss ports retained. Its odd loss ports have a Fourier basis indexed by pairs $`\{h,-h\}`$ with $`h\ne0`$. A signed cycle has length $`q'=q/\gcd(q,2)`$. [Physical matrix and its odd sector](counting-weak-transmission-channels-at-one-fixed-abel-attenuation.md)

Let $`E=-\ln u_n=o(Q)`$. Fix $`B>0`$ and $`0<\gamma<1/2`$. Choose a fixed integer $`k>B\ln2/\ln r`$ and put $`j=kn`$, $`L=-\ln u_j\le kE`$. In **every** consecutive window of $`p^\gamma\le U\le q'`$ odd Fourier loss ports, a subspace of dimension at least
```math
                             U\exp[-(1+o(1))L]                            \tag{1}
```
has transmission norm at most $`p^{-B}`$. Its basis vectors have disjoint supports in that window. Their starting frequencies can also be prescribed in pairs. For arbitrary $`c,z\in\mathbb F_p^\times`$ and any integer interval $`I`$ of $`U`$ sites, there are at least
```math
                             U\exp[-(2+o(1))L]                            \tag{2}
```
distinct $`t\in I`$ such that both $`cx^t`$ and $`(z/c)x^{-t}`$ start weak input vectors. All their supports are disjoint, including across the two windows when they occupy the same signed cycle. The two frequencies have product exactly $`z`$ in the field before passing to signed pairs. The inputs lie wholly in the respective prescribed windows. Their entire span satisfies the norm bound. By min–max these give squared transmission values at most $`p^{-2B}`$. The estimates are uniform in the windows, cosets and product.

## Finding two starts and controlling their terminal segments

Write $`f(h)=\cos^2(\pi h/p)`$ and $`F_j(h)=\prod_{i=0}^{j-1} f(x^i h)`$. Its additive Fourier coefficients are nonnegative, sum to one and have constant coefficient $`u_j`$. Bourgain's incomplete exponential sum for $`x,x^{-1}`$ gives, for some $`\delta=\delta(\gamma)>0`$,
```math
 \frac1U\sum_{t\in I}F_j(cx^t)F_j((z/c)x^{-t})
                       =u_j^2+O_\gamma(p^{-\delta}).                     \tag{3}
```
The two bases and their quotient have orders at least $`q/2`$. Each nonconstant pair of additive frequencies costs $`O_\gamma(p^{-\delta})`$, using the single-base estimate when one coefficient vanishes. Shifting $`I`$ only changes the scale factors. The single-window mean is likewise $`u_j+O_\gamma(p^{-\delta})`$. [Bourgain, Theorem 3.2](https://doi.org/10.1016/j.crma.2004.06.013) · [Complete-field product averages](multiplicative-windows-and-products-of-small-prime-cycle-frequencies.md)

Since $`u_j\ge u_n^k=p^{-o(1)}`$, deleting terms where either factor is below $`u_j/4`$ costs at most $`(1/2+o(1))u_j^2`$ in (3). We also require $`r^TF_T\le1`$ at each start. Take
```math
 T=\max\left(2j+2,\left\lceil\exp[20L/\ln(2+L)]\right\rceil\right).
```
Then $`\ln T=o(L)`$. Indeed $`L\ge E\gg n(\ln\ln n/\ln n)^3`$ by conditioning on a dissociated set of that size, while $`L\le kE=o(Q)`$ and $`j=kn`$. [Original-width rank bound](three-fixed-block-constructions-for-every-prime-cycle.md#an-unconditional-product-at-logarithmic-width)

Put $`A=\{1,x,\ldots,x^{T-1}\}`$. If $`r^TF_T(h)>1`$, the real part of $`|A|^{-1}\sum_{d\in A}e^{2\pi i dh/p}`$ exceeds $`1-2\ln r`$, since $`f(v)\le\exp[-(1-\cos(2\pi v/p))/2]`$. The short-segment higher additive energy estimate bounds the fraction of such starts in either prescribed window by
```math
 p^{-\delta+o(1)}
  +\exp\!\left[-(1/(2\ln2)-o(1))\ln T\ln\ln T\right]=o(e^{-2L}).
```
Indeed take the even absolute moment $`J=2^{1+\lfloor\log_2(\ln T/\ln\ln T)\rfloor}`$ of the normalized exponential sum. Its Fourier coefficients are nonnegative with sum one. Its window average therefore differs from its field mean by $`O_\gamma(p^{-\delta})`$. Markov costs only $`(1-2\ln r)^{-J}=\exp[o(\ln T)]`$, and $`T=p^{o(1)}<q`$. [Higher energy estimate and explicit exponent, (4)–(5)](the-time-delays-of-a-multiplicative-orbit-leaving-the-central-arc.md#an-explicit-higher-additive-energy-estimate)

Discard the first and last $`T+1`$ positions of $`I`$ so both supports stay within their windows. If the two windows meet in signed coordinates, overlap within one pair requires $`2t`$ to lie in a translate of $`[-T,T]`$ modulo $`q'`$. This costs $`O(T)`$ starts since $`U\le q'`$. These deletions cost $`o(Uu_j^2)`$. Each product is at most one, so at least $`c_0 Uu_j^2`$ pairs remain. Selecting a pair excludes only $`O(T)`$ other indices: each of the four possible intersections puts the other index in a translate of $`[-T,T]`$ modulo $`q'`$. Greedy selection gives (2). For (1) use the single mean, retaining $`\gg Uu_j`$ starts before the same disjoint selection.

## Localization in the physical loss ports

Let $`C`$ be the contraction on an odd signed Fourier cycle. Odd vectors vanish at physical zero, and the transition and its adjoint preserve this sector. The defect operators $`\Delta_C=(I-C^*C)^{1/2}`$ and $`\Delta_{C^*}=(I-CC^*)^{1/2}`$ are diagonal on the cycle. Consequently its odd loss ports reduce the actual transfer matrix. The Julia formula there gives
```math
 S(a)=-C^*+a\Delta_C(I-aC)^{-1}\Delta_{C^*},\qquad
 S(a)\Delta_{C^*}=\Delta_C(I-aC)^{-1}(aI-C^*).                         \tag{4}
```
The second identity follows by multiplying out using $`C^*\Delta_{C^*}=\Delta_C C^*`$.

At a selected start $`h`$ form $`w_h=\sum_{i=0}^{T-1}(rC^*)^i e_h`$ in the signed basis. The powers advance the frequency by $`x`$ and their coefficient magnitudes are $`r^i F_i(h)`$. Hence $`\|w_h\|\ge r^ju_j/4`$, while telescoping gives $`\|(aI-C^*)w_h\|\le a\sqrt2`$. Disjointness of both the supports and endpoint residuals gives $`\|(aI-C^*)w\|\ll_a(r^ju_j)^{-1}\|w\|`$ throughout the span. Thus $`\|C^*w\|\le(a+o(1))\|w\|`$ and $`\|\Delta_{C^*}w\|\gg_a\|w\|`$. The actual inputs $`\Delta_{C^*}w_h`$ remain supported on the chosen intervals. By (4) the transmission norm on their span is $`O_a((r^ju_j)^{-1})\le p^{-B}`$, since $`j\ln r-L\ge(B+\epsilon_0)Q`$ for some $`\epsilon_0>0`$ by the choice of $`k`$.

## An upper count on a specified window

At every such mark, let $`b`$ be the largest dissociated set among the first $`m=\lceil BQ\rceil`$ powers, with fixed $`B>0`$. On a window of $`U`$ sites as above, the number of singular values at most $`p^{-B}`$ of the actual transfer restricted to inputs in that window is at most
```math
 O(1)+(1+o(1))U 2^{b'/(2m-1)}
                (r/2)^{mb'/(2m-1)},\qquad
 b'=\min\{b,\lfloor\delta Q/(2\ln2)\rfloor\}.                            \tag{5}
```
This upper bound holds without any small-collision hypothesis. Take a dissociated set of $`b'`$ sites. Its $`2m-1`$ translates intersected with the original width cover each site $`b'`$ times. On each such mask $`J`$, the product of the weights has field mean exactly $`2^{-|J|}`$ by dissociation. Its mean on the orbit interval differs by $`O_\gamma(p^{-\delta})`$, a relative error $`o(1)`$ uniformly. Hölder thus bounds the window average of $`F_m^{b'/(2m-1)}`$ by $`(1+o(1))2^{-mb'/(2m-1)}`$. Markov at $`F_m>r^{-m}/2`$ gives the nonconstant term in (5). The reversed and shifted list used for the outgoing edges of $`C`$ satisfies the same estimate.

Cut the two cycle edges crossing the ends of the prescribed input window if it is proper. This changes $`C`$, its resolvent and each diagonal defect by bounded rank, so the Julia formula changes $`S(a)`$ by bounded rank. The window now reduces the transfer. Within it delete each remaining outgoing edge at a start whose original length-$`m`$ product exceeds $`r^{-m}/2`$. The resulting shift $`C_0`$ satisfies $`\|(rC_0)^m\|\le1/2`$, whence $`\|(aI-C_0)^{-1}\|\le2mr^m/a`$. Thus the window contraction after the two boundary cuts has at most the number of these further deletions of singular values of $`aI-C`$ below $`a/(2mr^m)`$. Its Julia transfer has the same singular values as $`(aI-C)(I-aC)^{-1}`$, and $`\|I-aC\|\le1+a`$. Since $`mr^m=o(p^B)`$, this gives (5). [Transfer singular values and rank comparison](counting-weak-transmission-channels-at-one-fixed-abel-attenuation.md#the-passive-scattering-matrix-and-the-exterior-resolvent)

The local upper bound still depends on the observed dissociation rank. At a hypothetical slow mark every long orbit window contains weak inputs at every prescribed fixed depth, with any specified product of starting frequencies. A uniform power saving at that depth on just the principal signed cycle, relative to its own length, would consequently imply the original binary growth conjecture.
