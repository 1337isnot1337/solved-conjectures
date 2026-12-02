# Where the full adapted-cusp energy lives

Use the original unweighted Salem synthesis in even trace degree $`d`$, with quaternion algebra split at all finite places. Let $`D`$ be the trace-field discriminant and assume $`d\to\infty`$, $`r=D^{1/d}\to\infty`$, and bounded Salem measure $`B`$. Let $`C`$ be the identity-cusp region $`Y=\prod y_j>1/D`$ on the adapted finite patch of compact mass $`\kappa'`$. With probability Haar measure $`\mu`$, write $`G_V=hL\,\mathcal T^*1_V\mathcal T`$ for the positive input Gram on a region $`V`$. We keep every joint input and every Fourier frequency.

For each $`0<\theta<1`$ there is a horizontally invariant $`S\subset C`$ of probability at most $`C_{B,\theta}^d\kappa'/D^2`$ such that eventually
```math
 \|G_{C\setminus S}\|\le\theta^d\|G_C\|,\qquad
 \mathrm{tr}\,G_{C\setminus S}\le\theta^d\mathrm{tr}\,G_C.              \tag{EL1}
```
Throughout $`S`$, $`D e^{-c_\theta d}\le U_\infty=DY\le D e^{c_\theta d}`$. For each fixed $`0<\alpha<1`$, exactly one rational line has normalized height at least $`D^{-\alpha}`$ there for all large $`d`$. The height itself satisfies a sharper law. For each $`\delta>0`$ put
```math
 \ell_* = 1-\gamma-\log(4\pi),\qquad
 V_\delta=C\cap\{\,|d^{-1}\log Y-\ell_*|>\delta\,\},
```
where $`\gamma`$ is Euler's constant. Both $`\|G_{V_\delta}\|/\|G_C\|`$ and $`\mathrm{tr}\,G_{V_\delta}/\mathrm{tr}\,G_C`$ are eventually at most $`e^{-c_\delta d}`$ for some $`c_\delta>0`$. These also give relative energy estimates on inputs carrying a specified fraction of the top cusp eigenvalue. [All frequencies and their positive Grams FC1–FC9](full-fourier-spectrum-of-the-adapted-cusp.md).

## Frequency and height cutoffs

For fixed $`K>1`$ the Gram on output frequencies of ideal norm $`A=N\eta>K^d`$ has operator norm and trace whose ratios to the corresponding total cusp quantities have degree-root upper limits at most $`1/K`$. Apply the proof of FC3 with this cutoff. For the pure binary terms use $`K^{-(1-t)d}\zeta_F(1+t)^4/\zeta_F(2+2t)`$ for fixed $`0<t<1`$. For the trace the generator multiplicity cancels against the exact unit-ideal trace. The mixed terms over all rows have normalized squared Hilbert–Schmidt norm at most $`C_B^d(\kappa'/L)D^{-3}`$, whose ratio to the unit eigenvalue tends to zero in degree-root. Take $`t\downarrow0`$. The full cusp Gram contains the unit Gram as a positive contribution at unit frequencies. [Frequency tail and mixed trace FC3](full-fourier-spectrum-of-the-adapted-cusp.md#the-protected-fraction-of-the-spectrum).

Fix one representative for each positive generator modulo base-unit squares with $`A\le K^d`$. There are at most $`2^{d-1}K^{2d}\zeta_F(2)\le C_K^d`$ representatives. For every representative and all its unit-square translates take the heights with
```math
                      \sum_j |\log(\eta_j y_j)|\le bd.                 \tag{EL2}
```
Their union with all horizontal coordinates defines $`S`$ modulo the cusp stabilizer. On it $`e^{-bd}/K^d\le Y\le e^{bd}`$, so it is embedded in $`C`$ eventually. The horizontal and finite probability factor is $`\kappa'/(2V_{\rm src}\sqrt D)`$ with $`V_{\rm src}=D^{3/2}\zeta_F(2)/\pi^d`$. For one orbit unfold the region, counting overlaps for an upper bound. In $`w_j=\log(\eta_j y_j)`$ the Haar height factor is $`A e^{-\sum w_j}\,dw`$. Its integral on the ball in EL2 is at most $`Ae^{bd}(2bd)^d/d!\le A C_b^d`$. Summing proves the claimed measure bound. The determinant inequality $`U_vU_{v'}\le1`$ for different rational lines gives the exact cusp count, since $`U_\infty>1/u`$ eventually for $`u=D^{-\alpha}<1`$. [Finite patch and exact Haar normalization PF6–PF7](protected-fourier-modes-on-the-principal-packet.md). [Normalized heights AH4](haar-mass-and-fourier-cost-of-lowering-the-adapted-cusp.md).

On a horizontally invariant set, Parseval expresses its Gram as a positive sum of row Grams. Upon unfolding each generator orbit, the scalar weight at $`\eta`$ is integrated against independent gamma variables $`T_j=\eta_j y_j`$ of shape two and rate $`4\pi`$, with the original restriction $`\prod T_j>A/D`$. For $`A\le K^d`$ this restriction retains probability at least $`1-(4\pi K/r)^d`$ by Markov's inequality and $`\mathbb E T_j^{-1}=4\pi`$. The fraction of a low row lost outside $`S`$ is therefore bounded by
```math
 \frac{e^{-bd}\bigl(\mathbb E \exp(|\log T_1|)\bigr)^d}{1-(4\pi K/r)^d}.
```
The expectation is finite because $`e^{|\log T|}\le T+T^{-1}`$. First choose $`K>2/\theta`$, then $`b`$ large enough. The positive Gram lost from the low rows is bounded in positive operator order by this scalar times the low Gram. Adding the high-row norm and trace bounds proves EL1.

For $`V_\delta`$, instead take $`K=e^{\delta/3}`$. The mean of $`\log T_j`$ is $`\psi(2)-\log(4\pi)=\ell_*`$, by the gamma integral. Its moment generating function is finite near zero. Exponential Markov bounds applied at small positive and negative parameters give $`\Pr(|d^{-1}\sum_j\log T_j-\ell_*|>\delta/2)\le 2e^{-c d}`$ for some $`c=c(\delta)>0`$. On the remaining part of a low row, $`d^{-1}\log Y=d^{-1}\sum_j\log T_j-d^{-1}\log A`$ lies within $`\delta`$ of $`\ell_*`$. Divide again by the retained probability. The high rows have relative degree-root at most $`e^{-\delta/3}`$, proving the height law.

## Global moments forced by the cusp

Take a unit input achieving the adapted-cusp operator norm, or take the principal binary input with constant quaternion coefficient from EC3. Write $`f`$ for its synthesized form, use its invariant scalar norm, and set $`s_f=\|1_Cf\|_2^2/\|f\|_2^2`$ on the entire original quotient. For the principal choice, $`hL\|1_Cf\|_2^2\ge B_{\rm ad}`$ by EC3. The full cusp norm is at most $`\exp(o_B(d))B_{\rm ad}`$ by PF13 and FC3. Thus for either choice and fixed $`\theta<1`$, EL1 gives $`\|1_Sf\|_2^2\ge\tfrac12\|1_Cf\|_2^2`$ eventually. Hölder's inequality on $`S`$ now gives, for every fixed $`p>1`$,
```math
 \frac{\|f\|_{2p}^{2p}}{\|f\|_2^{2p}}
  \ \ge\ \frac{(s_f/2)^p}{\mu(S)^{p-1}}
  \ \ge\ c_{B,p}^{\,d}\left(\frac{D^2}{\kappa'}\right)^{p-1}s_f^p .  \tag{EL3}
```
Here one may fix $`\theta=1/2`$. From PF6 and the gamma estimate, $`B_{\rm ad}\ge c^d(\kappa'/L)D^{-2}`$ eventually. The whole-quotient bound $`hL\|\mathcal T\|^2\le C_B^d/D`$ in MC1 therefore implies $`s_f\ge c_B^d(\kappa'/L)D^{-1}`$. In particular
```math
 \frac{\|f\|_{2p}^{2p}}{\|f\|_2^{2p}}
       \ge c_{B,p}^{\,d}\frac{\kappa'}{L^p}\,D^{p-2}.                 \tag{EL4}
```
For each fixed $`p>2`$ this is at least $`D^{p-2-o(1)}`$ since $`L\le\log B`$ and $`1/\kappa'\le C_B^d`$. Thus already the standardized sixth moment of the actual principal product grows at least as $`D^{1-o(1)}`$. The same argument with an essential supremum gives $`\|f\|_\infty^2/\|f\|_2^2\ge c_B^d D/L`$. [Unit coefficient EC2–EC3](covariance-outside-the-unit-return-sector.md). [Full synthesis bound MC1](discriminant-decay-of-the-full-multiplication-packet.md).

At the fourth moment, EL3 gives a tradeoff with the energy share of this cusp. For $`u\ge c_0^d/D`$ with fixed $`c_0>0`$, the HC1 Haar mean $`M=K_F/u`$ is at most $`D^{1/2+o(1)}`$ by AH1 and its unfolded first-moment proof. Consequently, if the standardized fourth moment on either of the two inputs is at most $`M`$, then
```math
                       s_f\le D^{-3/4+o(1)}.                           \tag{EL5}
```
We used $`\kappa'\le1`$, as the adapted compact is a subgroup of a maximal compact of volume one. Thus HC3's sufficient fourth-moment criterion in this range forces the identity cusp to carry a small fraction of the global energy in those directions. Formula EL4 at $`p=2`$ alone does not require the fourth moment to grow by a positive power of $`D`$. [Mean cusp count and fourth-moment transfer HC1–HC3](second-moment-for-coverage-by-the-adapted-cusps.md). [All-cusp Haar bound AH1](haar-mass-and-fourier-cost-of-lowering-the-adapted-cusp.md).
