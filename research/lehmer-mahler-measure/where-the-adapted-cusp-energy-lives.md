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

## A height bound for every input

Let $`T_1,\ldots,T_d`$ be independent gamma variables of shape two and rate $`4\pi`$. Write $`F_d(t)=\Pr(\sum_j\log T_j\ge t)`$ and, for $`y\ge 1/D`$, put $`\rho_d(y)=F_d(\log y)/F_d(-\log D)`$. Write $`G_{(1)}`$ for the Gram of the unit-ideal frequencies on $`C`$. In positive operator order, for the full input space,
```math
 \rho_d(y)G_{(1)}
 \ \preceq\ G_{C\cap\{Y\ge y\}}\ \preceq\ \rho_d(y)G_C .               \tag{EL6}
```
The upper bound applies even to inputs with arbitrarily little mass in this cusp.

Indeed the density of $`\log T_j`$ is proportional to $`\exp(2x-4\pi e^x)`$. Its product in the $`d`$ coordinates times the indicator of $`\sum_j x_j\ge t`$ is jointly log-concave in the coordinates and $`t`$. Integration over the coordinates preserves log-concavity. Thus $`F_d(t+\ell)/F_d(t)`$ decreases weakly in $`t`$ for every $`\ell\ge0`$, by concavity of the logarithm. A row of ideal norm $`A`$ retains exactly this ratio for $`t=\log(A/D)`$ and $`\ell=\log(Dy)`$. It is at most the ratio for $`A=1`$. Every horizontal row Gram is positive and the unit rows have exactly the specified ratio, proving both inequalities. [Prékopa's marginal theorem](https://acta.bibl.u-szeged.hu/14411/). [Exact row weights FC9](full-fourier-spectrum-of-the-adapted-cusp.md#high-frequencies-and-the-rank-estimate).

For either $`\Phi(H)=\|H\|`$ or $`\Phi(H)=\mathrm{tr}\,H`$, one has $`1\le\Phi(G_C)/\Phi(G_{(1)})\le\exp(o_B(d))`$ along the sequences above. Sum the pure binary estimate in the proof of FC3 over **all** ideal norms, using $`J_d((A/D)^{1/d})\le J_d(1/r)`$. Comparing to the unit norm or to the unit trace costs at most $`\zeta_F(2)^4/\zeta_F(4)`$ in each case, by PF12–PF13 and the generator multiplicity cancellation in FC3. The mixed trace divided by the unit norm is at most $`C_B^d/D`$ by FC1 and PF6. The squared norm of the sum of the two outputs costs at most twice the sum of squared norms, also for the Hilbert–Schmidt norm. The field Euler product at two has logarithm $`o_B(d)`$. Thus EL6 determines both the relative deep-cusp operator norm and the trace within a multiplicative $`\exp(o_B(d))`$, uniformly in the height threshold. [Unit Gram PF13](protected-fourier-modes-on-the-principal-packet.md#5-joint-bound-over-every-binary-class). [Norm and trace comparison FC3](full-fourier-spectrum-of-the-adapted-cusp.md#the-protected-fraction-of-the-spectrum).

In particular at every fixed $`x>\ell_*`$,
```math
 \lim_{d\to\infty} -\frac1d\log
 \frac{\Phi(G_{C\cap\{Y\ge e^{dx}\}})}{\Phi(G_C)}
 = \sup_{s\ge0}\{sx-\log m(s)\},\qquad
 m(s)=\frac{\Gamma(2+s)}{(4\pi)^s}.                                    \tag{EL7}
```
The denominator $`F_d(-\log D)`$ tends to one by the inverse-moment estimate after EL2. For the numerator, exponential Markov at $`s\ge0`$ gives the upper probability bound since $`m(s)=\mathbb E T_1^s`$. For the reverse rate fix $`\epsilon>0`$. Tilt each density by $`T_j^s/m(s)`$, choosing $`s>0`$ with $`(\log m)'(s)=x+\epsilon`$. Such an $`s`$ exists uniquely since the digamma function increases strictly on the positive reals and tends to infinity. Under this tilted product law, the average log lies in $`[x,x+2\epsilon]`$ with probability tending to one by the law of large numbers. Changing measure back gives a lower probability bound of $`m(s)^d e^{-ds(x+2\epsilon)}(1-o(1))`$. Let $`\epsilon`$ decrease to zero. The limiting $`s`$ attains the supremum in EL7.

For any fixed $`s>0`$ weight the cusp Gram by $`Y^s`$, writing the resulting operator as $`G_{C,s}`$. Layer integration of EL6, including the base term $`D^{-s}G_C`$, gives
```math
 b_{d,s}G_{(1)}\preceq G_{C,s}\preceq b_{d,s}G_C,\qquad
 b_{d,s}=\mathbb E\left[\left(\prod_j T_j\right)^s
                            \,\middle|\,\prod_jT_j\ge1/D\right].
                                                                         \tag{EL8}
```
Tilting by the $`s`$th power gives independent gamma variables of shape $`2+s`$ and the same rate. The numerator in the conditional expectation is $`m(s)^d`$ times the tilted retention probability, which is at least $`1-(4\pi/((1+s)r))^d`$ by the inverse moment. Consequently $`(\Phi(G_{C,s})/\Phi(G_C))^{1/d}\to m(s)`$. EL7–EL8 determine the upper height tail and all fixed positive height moments of this cusp contribution. Estimating the synthesis on the rest of the quotient is still necessary for the global period bound.

## The lower height tail

For $`0<q<1`$, retain the definition $`G_{C,-q}=hL\,\mathcal T^*1_C Y^{-q}\mathcal T`$. For the same two choices of $`\Phi`$,
```math
 \lim_{d\to\infty}\left(\frac{\Phi(G_{C,-q})}{\Phi(G_C)}\right)^{1/d}
       =m(-q)=(4\pi)^q\Gamma(2-q).                                     \tag{EL9}
```
In a pure binary row of norm $`A`$, the height is $`Y=(\prod T_j)/A`$. Extending its integral down to zero gives the untruncated, unweighted row weight times $`A^q m(-q)^d`$. Put $`p_d=F_d(-\log D)`$, the fraction of the unweighted unit row retained on $`C`$. Divide by $`\Phi(G_{(1)})`$ and apply the pure-binary comparison used for EL6. The result is at most
```math
 \frac{m(-q)^d}{p_d}
    \sum_{\mathfrak n}\frac{\tau_F(\mathfrak n)^2}{(N\mathfrak n)^{2-q}}
  =\frac{m(-q)^d}{p_d}\frac{\zeta_F(2-q)^4}{\zeta_F(4-2q)} .
```
The Euler factor is $`\exp(o_{B,q}(d))`$ for every fixed $`q<1`$. On the entire cusp $`Y^{-q}\le D^q`$, so the weighted mixed trace divided by the unweighted unit norm is at most $`C_B^d D^{q-1}`$ by FC1. Its degree-root tends to zero. Combining pure and mixed upper bounds as for EL6 gives the required upper limit. For the lower limit retain only the unit-ideal output rows. Tilting their gamma densities by $`T_j^{-q}`$ gives shape $`2-q>1`$, and the inverse moment bounds the discarded probability by $`(4\pi/((1-q)r))^d`$. Finally $`p_d\to1`$ and $`\Phi(G_C)/\Phi(G_{(1)})=\exp(o_B(d))`$.

Put $`x_0=\ell_*-1`$. In the following interval the lower tail has the unit-row rate:
```math
 \lim_{d\to\infty}-\frac{1}{d}\log
 \frac{\Phi(G_{C\cap\{Y\le e^{dx}\}})}{\Phi(G_C)}
 = I(x),\qquad
 I(x)=\sup_{s>-2}\{sx-\log m(s)\},\qquad x_0\le x<\ell_* .           \tag{EL10}
```
Indeed the Gram of the indicated region is at most $`e^{dqx}G_{C,-q}`$ in positive order. Optimizing EL9 over $`0<q<1`$ gives the rate lower bound $`I(x)`$ in this interval, including $`x_0`$ by taking the limit $`q\uparrow1`$. Here $`(\log m)'(-1)=\psi(1)-\log(4\pi)=\ell_*-1`$. For the reverse bound retain the positive unit-row Gram. Tilt a unit row to mean log $`x-\epsilon`$ and restrict the average log to $`[x-2\epsilon,x]`$, which is entirely above $`-\log r`$ eventually. Changing measure back and letting $`\epsilon\downarrow0`$ gives the matching exponent, by the same law of large numbers as for EL7. For fixed $`x<x_0`$ the same arguments bound the lower limit of the rate by $`-x-\log(4\pi)`$ and its upper limit by $`I(x)`$. At those heights the two exponents differ. The mixed-term and ideal-sum estimates used for EL9 both lose their saving at $`q=1`$.
